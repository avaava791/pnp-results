import GlobalBounds

/- Expose the oldest gate as a new independent input. Any cut of the
   residual function can be pulled back by charging one gate on each
   side, even if the two sides read the original inputs again. -/
namespace Peel
open List HalfFamily Cone Ports Rewire TailMin ScalarCost Maximum
variable {n k H a d : Nat} {q r : Bits → Bool}

def source (g : Gate) (x : Bits) := eval ⟨[g],.gate 0⟩ x []

def extend : Wire → Wire
  | .input 0 => .message 0
  | .input (i+1) => .input i
  | .message j => .message (j+1)
  | w => w

theorem charge (C : Circuit) (g : Gate) (msg : Packet) :
    ∃ K : Circuit, K.gates.length = C.gates.length+1 ∧
    ∀ x, eval K x (msg x) = eval C (source g x :: x) (msg x) := by
  let pre := (TailTable.change KeepChild.clear ⟨[g],.gate 0⟩).gates
  let sel : Nat → Wire := fun j => match j with
    | 0 => .gate 0
    | j+1 => .message j
  have v : Provides msg (fun x => source g x :: msg x) pre sel := by
    intro x j
    cases j with
    | succ j => rfl
    | zero =>
      change eval (TailTable.change KeepChild.clear ⟨[g],.gate 0⟩) x (msg x) =
        eval ⟨[g],.gate 0⟩ x []
      apply TailTable.change_ok
      intro s w
      cases w <;> rfl
  obtain ⟨K,b,t⟩ := tail v (TailTable.change extend C)
  refine ⟨K,by rw [b,TailTable.length_eq];rfl,?_⟩
  intro x
  rw [t]
  apply TailTable.change_ok
  intro s w
  cases w with
  | input j => cases j <;> rfl
  | _ => rfl

theorem put_back (g : Gate) (eq : ∀ x ∈ cube n, q x = r (source g x :: x))
    (w : One (n+1) r d a) : One n q (d+1) (a+1) := by
  obtain ⟨E,D,b,l,v⟩ := w
  obtain ⟨U,u,c⟩ := charge E g (fun _ => [])
  obtain ⟨K,j,t⟩ := charge D g (fun x => [eval U x []])
  refine ⟨U,K,by omega,by omega,?_⟩
  intro x hx
  rw [t,c,eq x hx,v _ (TriplePort.up hx _)]

def wire (t : Nat) : Wire → Wire
  | .input j => .input (j+1)
  | .gate j => if j = t then .input 0 else .gate j
  | w => w

theorem read_eq (s x : Bits) (b : Bool) (w : Wire) :
    Cone.read (b::x) [] s (wire s.length w) = Cone.read x [] (s++[b]) w := by
  cases w with
  | gate j =>
    by_cases h : j < s.length
    · simp [wire,Cone.read,Nat.ne_of_lt h,getElem?_append_left h]
    · rw [Cone.read,getElem?_append_right (Nat.le_of_not_lt h)]
      by_cases e : j = s.length
      · subst j; simp [wire,Cone.read]
      · have u : [b].length ≤ j - s.length := by simp;omega
        simp [wire,e,Cone.read,getElem?_eq_none (Nat.le_of_not_lt h),getElem?_eq_none u]
  | _ => rfl

def peel : List Gate → List Gate
  | [] => []
  | g::gs => ⟨g.op,wire gs.length g.left,wire gs.length g.right⟩ :: peel gs

theorem length (gs : List Gate) : (peel gs).length = gs.length := by
  induction gs <;> simp_all [peel]

theorem run_eq (gs : List Gate) (g : Gate) (x : Bits) :
    run x [] (gs++[g]) = run (source g x::x) [] (peel gs) ++ [source g x] := by
  induction gs with
  | nil => rfl
  | cons p gs ih =>
    have l := read_eq (run (source g x::x) [] (peel gs)) x (source g x)
    rw [CircuitList.run_len,length] at l
    simp only [cons_append,peel,run,ih,l]

theorem cut (sz : solo n q = H+1) :
    ∃ g r, solo (n+1) r = H ∧ ∀ x ∈ cube n, q x = r (source g x :: x) := by
  obtain ⟨⟨ys,o⟩,l,v⟩ := solo_optimal n q
  change ys.length = solo n q at l
  obtain ⟨gs,g,rfl⟩ : ∃ gs g, ys = gs ++ [g] := by
    have h : 0 < ys.reverse.length := by rw [length_reverse];omega
    cases eq : ys.reverse with
    | nil => rw [eq] at h; contradiction
    | cons g gs =>
      refine ⟨gs.reverse,g,?_⟩
      simpa using congrArg List.reverse eq
  simp only [length_append,length_nil,length_cons] at l
  let C : Circuit := ⟨peel gs,wire gs.length o⟩
  let f := fun x => eval C x []
  have eq : ∀ x ∈ cube n, q x = f (source g x :: x) := by
    intro x hx
    have z := read_eq (run (source g x::x) [] (peel gs)) x (source g x) o
    rw [CircuitList.run_len,length] at z
    rw [← v x hx]
    simp only [f,C,eval,run_eq,z]
  have t := solo_le (n:=n+1) (f:=f) (D:=C) (fun _ _ => rfl)
  change solo (n+1) f ≤ (peel gs).length at t
  rw [length] at t
  obtain ⟨P,c,m⟩ := solo_optimal (n+1) f
  obtain ⟨K,e,r⟩ := charge P g (fun _ => [])
  have b : solo n q ≤ K.gates.length := solo_le (D:=K)
    (fun x hx => by rw [r,m _ (TriplePort.up hx _),eq _ hx])
  exact ⟨g,f,by omega,eq⟩

theorem step (pos : 1 ≤ H) (many : 2 ≤ k) :
    maximum (H+1) k ≤ maximum H k + k := by
  obtain ⟨q,sz,opt⟩ := best H many
  obtain ⟨g,r,s,e⟩ := cut sz
  obtain ⟨h,rfl⟩ : ∃ h, H = h+1 := ⟨H-1,by omega⟩
  obtain ⟨a,c,d,_,w,b⟩ := pair (h+1+1+1+1) k h r
  have l := compare k s
  have hi := (ScalarCost.iff_le (k:=k) (h:=h+1)).mpr ⟨a+1,Nat.succ_le_succ c,d+1,Nat.le_refl _,put_back g e w⟩
  rw [Nat.mul_succ] at hi
  omega

theorem iterated (pos : 1 ≤ H) (many : 2 ≤ k) (b : Nat) :
    maximum (H+b) k ≤ maximum H k + k*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have t := step (H:=H+b) (by omega) many
    rw [Nat.mul_succ,← Nat.add_assoc H b 1]
    omega

theorem six_onwards (big : 6 ≤ H) (many : 2 ≤ k) :
    maximum H k + 3 ≤ k*(H-2) := by
  have b := iterated (H:=6) (by decide) many (H-6)
  rw [show 6+(H-6) = H by omega,TripleExact.maximum_six many] at b
  rw [show H-2 = H-6+4 by omega,Nat.mul_add]
  omega

theorem rate_step (pos : 1 ≤ H) :
    MaxAffine.rate (H+1) ≤ MaxAffine.rate H + 1 := by
  obtain ⟨u,_,a,_,_,v⟩ := MaxAffine.coefficients H pos
  obtain ⟨_,_,b,_,_,w⟩ := MaxAffine.coefficients (H+1) (by omega)
  have l := v (H+2) (by omega) (by omega)
  have r := w (H+2) (by omega) (by omega)
  have t := step (k:=H+2) pos (by omega)
  by_cases e : MaxAffine.rate H + 2 ≤ MaxAffine.rate (H+1)
  · have m := Nat.mul_le_mul_left (H+2) e
    rw [Nat.mul_add] at m
    omega
  · omega

end Peel
