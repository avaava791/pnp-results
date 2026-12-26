import MaskSets
import CenterPlan

/- Truth tables on six input bits, with the same normalization as in
   MaskBridge. Reuse its encoding and Boolean operation lemmas. -/
namespace SixParity
open List HalfFamily Ports
open MaskSpec (codes step reach)
open MaskBridge (pack at_bit select selected legal pad)

def s0 : List Nat := [0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,
  0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def q (x : Bits) : Bool :=
  let g := x[0]?.getD false ^^ x[1]?.getD false
  (g ^^ (x[4]?.getD false ^^ x[5]?.getD false)) &&
    !(g ^^ (x[2]?.getD false ^^ x[3]?.getD false))

def origin : Bits := [false,false,false,false,false,false]

def rows := (range 64).map (fun i =>
  [i.testBit 0,i.testBit 1,i.testBit 2,i.testBit 3,i.testBit 4,i.testBit 5])

def mask (f : Bits → Bool) := pack rows (fun x => f x ^^ f origin)

theorem valid {i : Nat} {x : Bits} (e : rows[i]? = some x) : x ∈ cube 6 := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp (mem_of_getElem? e)
  exact (cube_mem _ _).mpr rfl

theorem congruent {f g : Bits → Bool} (eq : ∀ x ∈ cube 6, f x = g x) :
    mask f = mask g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,at_bit]
  cases e : rows[i]? with
  | none => rfl
  | some x => simp only [Option.map_some,Option.getD_some,eq _ (valid e),
      eq origin ((cube_mem _ _).mpr rfl)]

theorem constant (b : Bool) : mask (fun _ => b) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,at_bit]
  cases rows[i]? <;> simp

theorem gate (op : Bool → Bool → Bool) (f g : Bits → Bool) :
    mask (fun x => op (f x) (g x)) ∈ codes (mask f) (mask g) := by
  let adj := fun a b => op (a ^^ f origin) (b ^^ g origin) ^^ op (f origin) (g origin)
  have z : adj false false = false := by simp [adj]
  have eq : mask (fun x => op (f x) (g x)) = select adj (mask f) (mask g) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [selected _ z]
    simp only [mask,at_bit]
    cases e : rows[i]? with
    | none => exact z.symm
    | some x =>
      simp [adj]
  rw [eq]
  exact legal _ _ _

theorem input (j : Nat) : mask (fun x => x[j]?.getD false) ∈ s0 := by
  by_cases lt : j < 6
  · have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have eq : mask (fun x => x[j]?.getD false) = mask (fun _ => false) := by
      apply congruent
      intro x hx
      have n : x.length ≤ j := by rw [(cube_mem _ _).mp hx]; omega
      simp [getElem?_eq_none n]
    rw [eq,constant]
    exact mem_cons_self

theorem truth : mask q = 0x0660900990090660 := by decide +kernel

def signal (m : Bits → Bits) (gs : List Cone.Gate) (w : Cone.Wire) (x : Bits) :=
  Cone.read x (m x) (Cone.run x (m x) gs) w

def Covers (m : Bits → Bits) (gs : List Cone.Gate) (s : List Nat) :=
  ∀ w, mask (signal m gs w) ∈ s

theorem start {m : Bits → Bits} {s : List Nat} (r : s0 ⊆ s)
    (free : ∀ i : Nat, mask (fun x => (m x)[i]?.getD false) ∈ s) : Covers m [] s := by
  intro w
  cases w with
  | input i => exact r (input i)
  | message j => exact free j
  | fixed b => exact r ((constant b).symm ▸ (show 0 ∈ s0 from mem_cons_self))
  | gate i =>
    have eq : signal m [] (.gate i) = fun _ => false := rfl
    rw [eq,constant]
    exact r mem_cons_self

theorem update {m : Bits → Bits} {s : List Nat} {gs : List Cone.Gate}
    (c : Covers m gs s) (g : Cone.Gate) :
    ∃ u, step s u ∧ Covers m (g::gs) (u::s) := by
  refine ⟨mask (signal m (g::gs) (.gate 0)),
    ⟨_,c g.left,_,c g.right,gate g.op _ _⟩,?_⟩
  intro w
  by_cases e : w = .gate 0
  · subst w
    exact mem_cons_self
  · have eq : signal m (g::gs) w = signal m gs (Cone.older w) := by
      funext x
      exact Cone.read_older _ _ _ _ _ e
    rw [eq]
    exact mem_cons_of_mem _ (c _)

theorem walk {m : Bits → Bits} {s : List Nat} (init : Covers m [] s)
    (gs : List Cone.Gate) (z k : Nat)
    (done : ∀ t, Covers m gs t → reach t k z) :
    reach s (gs.length + k) z := by
  induction gs generalizing k with
  | nil => rw [length_nil,Nat.zero_add]; exact done s init
  | cons g gs ih =>
    rw [length_cons,Nat.succ_add]
    apply ih (k+1)
    intro t c
    obtain ⟨u,ok,cover⟩ := update c g
    exact ⟨u,ok,done _ cover⟩

theorem circuit {m : Bits → Bits} {s : List Nat} (init : Covers m [] s)
    (D : Cone.Circuit) {k : Nat} (le : D.gates.length ≤ k) :
    reach s k (mask (fun x => Cone.eval D x (m x))) := by
  have w := walk init D.gates (mask (fun x => Cone.eval D x (m x))) (k-D.gates.length)
    (fun _ c => pad (c D.out) _)
  rwa [Nat.add_sub_of_le le] at w

theorem first (E : Cone.Circuit) {a : Nat} (le : E.gates.length ≤ a) :
    reach s0 a (mask (fun x => Cone.eval E x [])) := by
  have init : Covers (fun _ => []) [] s0 := by
    apply start (fun _ h => h)
    intro i
    change mask (fun _ => false) ∈ s0
    rw [constant]
    exact mem_cons_self
  exact circuit init E le

theorem second (D : Cone.Circuit) (f : Bits → Bool) {d : Nat} (le : D.gates.length ≤ d) :
    reach (mask f :: s0) d (mask (fun x => Cone.eval D x [f x])) := by
  have init : Covers (fun x => [f x]) [] (mask f :: s0) := by
    apply start (fun _ h => mem_cons_of_mem _ h)
    intro i
    cases i with
    | zero => exact mem_cons_self
    | succ j =>
      change mask (fun _ => false) ∈ mask f :: s0
      rw [constant]
      exact mem_cons_of_mem _ mem_cons_self
  exact circuit init D le

theorem bridge {d a : Nat} (h : One 6 q d a) :
    ∃ u, reach s0 a u ∧ reach (u::s0) d 0x0660900990090660 := by
  obtain ⟨E,D,e,l,ok⟩ := h
  let f := fun x => Cone.eval E x []
  have cap := second D f l
  have eq := congruent (f:=fun x => Cone.eval D x [f x]) (g:=q) ok
  rw [eq,truth] at cap
  exact ⟨_,first E e,cap⟩

def six : Cone.Circuit :=
  ⟨[⟨fun a b => a && !b, .gate 0, .gate 1⟩,
    ⟨Bool.xor, .gate 3, .gate 1⟩,
    ⟨Bool.xor, .gate 2, .gate 1⟩,
    ⟨Bool.xor, .input 4, .input 5⟩,
    ⟨Bool.xor, .input 2, .input 3⟩,
    ⟨Bool.xor, .input 0, .input 1⟩],.gate 0⟩

theorem upper : TailMin.solo 6 q ≤ 6 :=
  TailMin.solo_le (D:=six) (fun _ _ => rfl)

theorem zero : q (CenterPlan.base 6) = false := rfl

end SixParity
