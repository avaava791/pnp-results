import ScalarCost

/- A deliberately elementary finite search space: all addresses including
   a single shared port, all sixteen truth tables and all edge orders in a
   topological listing. Invalid addresses are canonicalized to false. -/
namespace CircuitList
open List HalfFamily Cone Ports
variable {n b t d a : Nat} {q : Bits → Bool}

def bit : List Bool := [false,true]
def tab (a b c d x y : Bool) : Bool :=
  if x then (if y then d else c) else (if y then b else a)

def tables : List (Bool → Bool → Bool) :=
  bit.flatMap fun a => bit.flatMap fun b => bit.flatMap fun c => bit.map (tab a b c)

theorem all_ops (f : Bool → Bool → Bool) : f ∈ tables := by
  have b : ∀ x, x ∈ bit := by intro x; cases x <;> simp [bit]
  refine mem_flatMap.mpr ⟨_,b (f false false),mem_flatMap.mpr ⟨_,b (f false true),
    mem_flatMap.mpr ⟨_,b (f true false),mem_map.mpr ⟨_,b (f true true),?_⟩⟩⟩⟩
  funext x y
  cases x <;> cases y <;> rfl

def wires (n t : Nat) : List Wire :=
  [.fixed false,.fixed true,.message 0] ++ (range n).map Wire.input ++ (range t).map Wire.gate

def clip (n t : Nat) : Wire → Wire
  | .input i => if i < n then .input i else .fixed false
  | .message j => if j = 0 then .message 0 else .fixed false
  | .gate j => if j < t then .gate j else .fixed false
  | .fixed b => .fixed b

theorem allowed (n t : Nat) (w : Wire) : clip n t w ∈ wires n t := by
  cases w with
  | fixed b => cases b <;> simp [clip,wires]
  | input i => by_cases h : i < n <;> simp [wires,clip,h]
  | message j => by_cases h : j = 0 <;> simp [wires,clip,h]
  | gate i => by_cases h : i < t <;> simp [wires,clip,h]

theorem same {x m s : Bits} (hx : x ∈ cube n) (hm : m.length ≤ 1) (hs : s.length = t) (w : Wire) :
    Cone.read x m s (clip n t w) = Cone.read x m s w := by
  rw [cube_mem] at hx
  cases w with
  | fixed b => rfl
  | input i =>
    by_cases h : i < n
    · simp [clip,h]
    · simp [clip,h,Cone.read,getElem?_eq_none (show x.length ≤ i by omega)]
  | message i =>
    by_cases h : i = 0
    · subst i; rfl
    · simp [clip,h,Cone.read,getElem?_eq_none (show m.length ≤ i by omega)]
  | gate i =>
    by_cases h : i < t
    · simp [clip,h]
    · simp [clip,h,Cone.read,getElem?_eq_none (show s.length ≤ i by omega)]

def choices (n t : Nat) : List Gate :=
  tables.flatMap fun f => (wires n t).flatMap fun u => (wires n t).map fun v => ⟨f,u,v⟩

def builds (n : Nat) : Nat → List (List Gate)
  | 0 => [[]]
  | j+1 => (builds n j).flatMap fun gs => (choices n j).map (fun g => g::gs)

theorem run_len (gs : List Gate) (x m : Bits) : (run x m gs).length = gs.length := by
  induction gs <;> simp_all [run]

theorem lengths {gs : List Gate} (u : gs ∈ builds n t) : gs.length = t := by
  induction t generalizing gs with
  | zero => simp [builds] at u; simp [u]
  | succ j ih =>
    obtain ⟨ys,h,y⟩ := mem_flatMap.mp u
    obtain ⟨g,_,rfl⟩ := mem_map.mp y
    exact congrArg Nat.succ (ih h)

theorem complete (n : Nat) (gs : List Gate) :
    ∃ ys ∈ builds n gs.length, ∀ x ∈ cube n, ∀ m : Bits, m.length ≤ 1 → run x m ys = run x m gs := by
  induction gs with
  | nil => exact ⟨[],mem_cons_self,fun _ _ _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨ys,u,w⟩ := ih
    let c := clip n gs.length
    let G : Gate := ⟨g.op,c g.left,c g.right⟩
    have l : G ∈ choices n gs.length :=
      mem_flatMap.mpr ⟨_,all_ops g.op,mem_flatMap.mpr ⟨_,allowed _ _ g.left,
        mem_map.mpr ⟨_,allowed _ _ g.right,rfl⟩⟩⟩
    refine ⟨G::ys,mem_flatMap.mpr ⟨ys,u,mem_map.mpr ⟨G,l,rfl⟩⟩,?_⟩
    intro x hx m hm
    simp only [run,w x hx m hm,G,c,same hx hm (run_len gs x m)]

def programs (n b : Nat) : List Circuit :=
  (range (b+1)).flatMap fun j =>
    (builds n j).flatMap fun gs => (wires n j).map fun w => ⟨gs,w⟩

theorem sound {C : Circuit} (u : C ∈ programs n b) : C.gates.length ≤ b := by
  obtain ⟨j,h,l⟩ := mem_flatMap.mp u
  obtain ⟨gs,t,z⟩ := mem_flatMap.mp l
  obtain ⟨w,_,rfl⟩ := mem_map.mp z
  exact Nat.le_trans (Nat.le_of_eq (lengths t)) (Nat.le_of_lt_succ (mem_range.mp h))

theorem represent (n : Nat) (C : Circuit) (cap : C.gates.length ≤ b) :
    ∃ D ∈ programs n b, ∀ x ∈ cube n, ∀ m : Bits, m.length ≤ 1 → eval D x m = eval C x m := by
  obtain ⟨ys,u,w⟩ := complete n C.gates
  refine ⟨⟨ys,clip n C.gates.length C.out⟩,mem_flatMap.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le cap),
    mem_flatMap.mpr ⟨ys,u,mem_map.mpr ⟨_,allowed _ _ C.out,rfl⟩⟩⟩,?_⟩
  intro x hx m hm
  simp only [eval,w x hx m hm,same hx hm (run_len C.gates x m)]

def test (n : Nat) (q : Bits → Bool) (d a : Nat) : Bool :=
  (programs n a).any fun E => (programs n d).any fun D =>
    (cube n).all fun x => eval D x [eval E x []] == q x

theorem test_iff : test n q d a = true ↔ One n q d a := by
  simp only [test,any_eq_true,all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨E,e,D,l,v⟩
    exact ⟨E,D,sound e,sound l,v⟩
  · rintro ⟨E,D,e,l,v⟩
    obtain ⟨E',h,w⟩ := represent n E e
    obtain ⟨D',p,s⟩ := represent n D l
    exact ⟨E',h,D',p,fun x hx => by rw [s x hx _ (Nat.le_refl _),w x hx [] (by decide),v x hx]⟩

end CircuitList
