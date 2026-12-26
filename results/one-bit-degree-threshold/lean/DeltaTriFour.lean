import DeltaTriLift

/- A six-input target with four protected coordinates. A seven-gate
   two-omission obstruction suffices for a three-quarters lower bound
   at all budgets, independently of the variable-size core. -/
namespace DeltaTriFour
open List HalfFamily DeltaDescent LiftWeight DeltaExpand DeltaCone MaxAffine
open DeltaDegree (AtMost)
open TailMin (solo)

/-- Put the spare H%4+1 bits into the first marked blocks. -/
def weights (H : Nat) : Nat → Nat
  | 0 => H/4
  | 2 => if 1 ≤ H%4 then H/4 else H/4-1
  | 4 => if 2 ≤ H%4 then H/4 else H/4-1
  | 5 => if 3 ≤ H%4 then H/4 else H/4-1
  | _ => 1

def required (H : Nat) := H-3-H/4
variable {H : Nat}

theorem size (room : 7 ≤ H) : total 6 (weights H) = 6+(H-7) := by
  rw [total,show range 6 = [0,1,2,3,4,5] from rfl]
  simp only [map_cons,map_nil,sum_cons,sum_nil,weights]
  split <;> split <;> split <;> omega

theorem positive (room : 7 ≤ H) : ∀ i < 6, 1 ≤ weights H i := by
  intro i _
  unfold weights
  split <;> try omega
  all_goals split <;> omega

theorem exists_path (room : 7 ≤ H) :
    ∃ P, Path 6 (H-7) (weights H) P :=
  DeltaExpand.exists_path (positive room) (size room)

private theorem hidden (H : Nat) (V : Nat → Bool) :
    total 6 (weights H) ≤ cost 6 (weights H) V + 2 +
      H/4*(miss [0,2,4,5] V).length := by
  have pay (i : Nat) (h : weights H i ≤ H/4) :
      weights H i ≤ (if V i then weights H i else 0) +
        H/4 * (if !V i then 1 else 0) := by
    cases V i <;> simp [h]
  have p := pay 0 (by rw [weights];omega)
  have q := pay 2 (by rw [weights];split <;> omega)
  have r := pay 4 (by rw [weights];split <;> omega)
  have t := pay 5 (by rw [weights];split <;> omega)
  have len (l : List Nat) : (miss l V).length =
      (l.map fun i => if !V i then 1 else 0).sum := by
    unfold miss
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases v : V i <;> simp [v,ih] <;> omega
  rw [len,cost,total,total,show range 6 = [0,1,2,3,4,5] from rfl]
  simp only [map_cons,map_nil,sum_cons,sum_nil,Nat.mul_add]
  have one : weights H 1 = 1 := rfl
  have three : weights H 3 = 1 := rfl
  omega

theorem missed (room : 7 ≤ H) (V : Nat → Bool)
    (low : cost 6 (weights H) V < required H) : 2 ≤ (miss [0,2,4,5] V).length := by
  apply Nat.le_of_not_gt
  intro bad
  have loss := hidden H V
  rw [size room] at loss
  have x := Nat.mul_le_mul_left (H/4) (show (miss [0,2,4,5] V).length ≤ 1 by omega)
  rw [Nat.mul_one] at x
  unfold required at low
  omega

variable (fn : Bits → Bool) (upper : solo 6 fn ≤ 7)
  (degree : ∀ {k w P}, Path 6 k w P → AtMost (6+k) 3 (fun x => fn (P x)))
  (strong : ∀ V : Nat → Bool, 2 ≤ (miss [0,2,4,5] V).length → LiftMap.Robust 6 7 fn V)

include upper degree strong

theorem construction (room : 7 ≤ H) {P : Bits → Bits}
    (path : Path 6 (H-7) (weights H) P) :
    let f := fun x => fn (P x)
    Essential (H-1) f ∧ AtMost (H-1) 3 f ∧ Hard (H-1) H (required H) f ∧
      DeltaVisibility.Requires (H-1) H (required H) f := by
  have pos : 0 < required H := by unfold required;omega
  have pay (V : Nat → Bool) (low : cost 6 (weights H) V < required H) :=
    strong V (missed room V low)
  have c := DeltaExpand.family path (by decide : 0 < 7) fn upper pay pos
    (by unfold required;omega)
  have rb := transfer path (by decide : 0 < 7) fn pay
  have deg := degree path
  have total : 7+(H-7) = H := by omega
  have arity : 6+(H-7) = H-1 := by omega
  rw [total,arity] at c rb
  rw [arity] at deg
  refine ⟨DeltaProfile.essential (rb _ ?_),deg,c,DeltaVisibility.of_robust rb⟩
  have none (xs : List Nat) : xs.filter (fun _ => false) = [] :=
    eq_nil_iff_forall_not_mem.mpr fun j h => Bool.false_ne_true (mem_filter.mp h).2
  rw [LiftWeight.count,none,length_nil]
  exact pos

theorem witness (H : Nat) (room : 7 ≤ H) :
    ∃ f, Essential (H-1) f ∧ AtMost (H-1) 3 f ∧ Hard (H-1) H (required H) f ∧
      DeltaVisibility.Requires (H-1) H (required H) f := by
  obtain ⟨P,path⟩ := exists_path room
  exact ⟨_,construction fn upper degree strong room path⟩

theorem bounds (H : Nat) (room : 7 ≤ H) :
    ∃ d, DeltaTri.Optimal H d ∧ H-3-H/4 ≤ d ∧ d ≤ rate H ∧ rate H ≤ H := by
  obtain ⟨_,e,q,h,_⟩ := witness fn upper degree strong H room
  exact DeltaTri.optimize (by omega) e q h (by omega)

theorem all_bounds (H : Nat) (pos : 1 ≤ H) :
    ∃ d, DeltaTri.Optimal H d ∧ 3*H ≤ 4*d+12 ∧ d ≤ rate H ∧ rate H ≤ H := by
  by_cases room : 7 ≤ H
  · obtain ⟨d,ok,lo,hi,top⟩ := bounds fn upper degree strong H room
    exact ⟨d,ok,by omega,hi,top⟩
  obtain ⟨d,ok,lo,hi,top⟩ := DeltaTri.exists_optimal H pos
  exact ⟨d,ok,by omega,hi,top⟩


/-- At excess two, the cubic maximum with all coordinates essential. -/
def Profile (H d : Nat) :=
  (∃ f, Essential (H-1) f ∧ AtMost (H-1) 3 f ∧ Hard (H-1) H d f) ∧
  ∀ f, Essential (H-1) f → AtMost (H-1) 3 f → solo (H-1) f = H →
    ∃ E, solo (H-1) E < H ∧ TailMin.fee (H-1) E f ≤ d

omit upper degree strong in
theorem unique {d d' : Nat} (a : Profile H d) (b : Profile H d') : d=d' := by
  obtain ⟨⟨f,e,q,h⟩,lo⟩ := a
  obtain ⟨⟨g,y,t,k⟩,up⟩ := b
  obtain ⟨E,c,u⟩ := up _ e q h.1
  obtain ⟨A,s,w⟩ := lo _ y t k.1
  exact Nat.le_antisymm (Nat.le_trans (h.2 E c) u) (Nat.le_trans (k.2 A s) w)

/-- The two sides differ by at most three gates. -/
theorem profile (H : Nat) (room : 7 ≤ H) :
    ∃ d, Profile H d ∧ H-3-H/4 ≤ d ∧ 4*d ≤ 3*H+1 := by
  obtain ⟨f,ess,deg,cost,_⟩ := witness fn upper degree strong H room
  let Q := fun s => ∃ g, Essential (H-1) g ∧ AtMost (H-1) 3 g ∧ Hard (H-1) H (H-s) g
  have init : Q (3+H/4) := by
    refine ⟨f,ess,deg,?_⟩
    rw [show H-(3+H/4) = required H by unfold required;omega]
    exact cost
  obtain ⟨s,⟨g,full,cert,hard⟩,best⟩ := DeltaProfile.first Q _ init
  have a := best _ init
  have b := (DeltaCone.bound hard full).2
  rw [show H+1-(H-1)+2 = 4 by omega] at b
  refine ⟨H-s,⟨⟨g,full,cert,hard⟩,?_⟩,by omega,by omega⟩
  intro h need cube price
  apply Classical.byContradiction
  intro fail
  have better : Q (s-1) := by
    refine ⟨h,need,cube,price,?_⟩
    intro E small
    have bad : ¬TailMin.fee (H-1) E h ≤ H-s := fun le => fail ⟨E,small,le⟩
    omega
  have := best _ better
  omega

/-- The cubic optimum at fixed excess two divided by H tends to 3/4. -/
theorem profile_modulus (j H : Nat) (room : 7 ≤ H) (large : 12*j < H) :
    ∃ d, Profile H d ∧ j*(3*H) < j*(4*d)+H ∧ j*(4*d) < j*(3*H)+H := by
  obtain ⟨d,ok,lo,hi⟩ := profile fn upper degree strong H room
  have a := Nat.mul_le_mul_left j (show 3*H ≤ 4*d+12 by omega)
  have b := Nat.mul_le_mul_left j hi
  rw [Nat.mul_add,Nat.mul_comm j 12] at a
  rw [Nat.mul_add,Nat.mul_one] at b
  exact ⟨d,ok,by omega,by omega⟩

/-- A strict gap between the maxima from budget 41 onwards. -/
theorem gap (H : Nat) (room : 41 ≤ H) :
    ∃ a b, DeltaQuad.Optimal H a ∧ DeltaTri.Optimal H b ∧ a < b := by
  obtain ⟨a,q,_,u,_⟩ := DeltaQuad.bounds H (by omega)
  obtain ⟨b,t,l,_⟩ := bounds fn upper degree strong H (by omega)
  exact ⟨a,b,q,t,by omega⟩

omit upper degree strong in
private theorem enough {N d : Nat} {f : Bits → Bool} (size : Hard N H d f) (big : 2 ≤ H) :
    2 ≤ N := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨D,len,ok⟩ := Aggregate.circuit
    (Aggregate.join (Aggregate.raw 0) (Aggregate.raw 0) (fun a _ => f ([a].take N)))
  have le : solo N f ≤ D.gates.length := by
    apply TailMin.solo_le
    intro x hx
    rw [ok]
    have eq := (cube_mem _ _).mp hx
    rw [← eq]
    cases x with
    | nil => rfl
    | cons b t =>
      rw [length_cons] at eq
      have := eq_nil_of_length_eq_zero (show t.length = 0 by omega)
      subst t; rfl
  rw [size.1,len] at le
  omega

/-- Beyond the gap threshold every cubic optimizer is nonquadratic,
    and its minimum circuit has at least two excess gates. -/
theorem rigidity {N d : Nat} {f : Bits → Bool} (room : 41 ≤ H)
    (opt : DeltaTri.Optimal H d) (hard : Hard N H d f) (full : Essential N f) :
    2 ≤ N ∧ N ≤ H-1 ∧ ¬DeltaDerivative.Quadratic N f := by
  obtain ⟨a,b,q,t,lt⟩ := gap fn upper degree strong H room
  have eq := DeltaTri.unique opt t
  have hn := enough hard (by omega)
  refine ⟨hn,?_,?_⟩
  · obtain ⟨e,s,lo,_⟩ := bounds fn upper degree strong H (by omega)
    have same := DeltaTri.unique opt s
    have u := (DeltaCone.bound hard full).2
    apply Nat.le_of_not_gt
    intro high
    have m := Nat.mul_le_mul_right (H-d) (show H+1-N+2 ≤ 3 by omega)
    omega
  · intro quad
    obtain ⟨E,cost,le⟩ := q.2 N f hn full quad hard.1
    have low := hard.2 E cost
    omega

theorem profile_limit (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, Profile H d ∧ j*(3*H) < j*(4*d)+H ∧ j*(4*d) < j*(3*H)+H := by
  refine ⟨12*j+7,fun H h => profile_modulus fn upper degree strong j H (by omega) (by omega)⟩

end DeltaTriFour
