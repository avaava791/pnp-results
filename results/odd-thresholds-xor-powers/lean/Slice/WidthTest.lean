import Slice.Extremal

/-! An unconditional single multiplicity criterion for the two actual
optima. No assumption about residual catalogues, pair extension, or
the existence of lower-bound examples is needed. -/
namespace Slice.WidthTest
open Slice.CounterFamily

variable {D i j : Nat} {f : Word D → Bool} {fixed : Bool}

/-- The same odd zero sum works at every larger odd multiplicity. -/
theorem upward (oi : i%2=1) (oj : j%2=1) (le : i ≤ j)
    (eq : Sharp.Equality f fixed i) : Sharp.Equality f fixed j := by
  obtain ⟨_,ref,_⟩ := (Extremal.finite_iff f fixed).mp ⟨i,oi,eq⟩
  obtain ⟨ys,sub,nd,len,odd,sum⟩ := (Extremal.parity ref oi).mp eq
  exact (Extremal.parity ref oj).mpr ⟨ys,sub,nd,Nat.le_trans len le,odd,sum⟩

theorem first_exists (oj : j%2=1) (eq : Sharp.Equality f fixed j) :
    ∃ i, First f fixed i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : ∃ i, i < j ∧ i%2=1 ∧ Sharp.Equality f fixed i
    · obtain ⟨i,lt,oi,yes⟩ := h
      exact ih i lt oi yes
    · exact ⟨j,oj,eq,fun i oi yes => Nat.le_of_not_lt (fun lt => h ⟨i,lt,oi,yes⟩)⟩

/-- For each convention the set of odd hits, when nonempty, is
exactly the odd tail beginning at the least one. -/
theorem tail_iff (first : First f fixed i) (oj : j%2=1) :
    Sharp.Equality f fixed j ↔ i ≤ j :=
  ⟨first.2.2 j oj,fun le => upward first.1 oj le first.2.1⟩

/-- The test multiplicity depends on the width alone. -/
theorem finite_iff (f : Word D → Bool) (fixed : Bool) :
    (∃ j, j%2=1 ∧ Sharp.Equality f fixed j) ↔
      Sharp.Equality f fixed (8*2^((D+1)^2 / 8)-1) := by
  have odd : (8*2^((D+1)^2 / 8)-1)%2=1 := by
    have : 0 < (2:Nat)^((D+1)^2 / 8) := Nat.pow_pos (by decide)
    omega
  refine ⟨?_,fun yes => ⟨_,odd,yes⟩⟩
  rintro ⟨j,oj,eq⟩
  obtain ⟨i,first⟩ := first_exists oj eq
  exact (tail_iff first odd).mpr (Extremal.upper D fixed f i first)

end Slice.WidthTest
