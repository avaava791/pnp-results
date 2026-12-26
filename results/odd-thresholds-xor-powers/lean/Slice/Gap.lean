import Slice.Transfer

/-!
Finite approximation gap.  A nonnegative rational estimate is encoded as
a numerator and a positive denominator.  The factor here is 2^n, where n
is the length of the *source* instance.  Relating n to the encoded circuit
length, as well as building the instance, is part of the paper reduction.
-/
namespace Slice.Gap
open Slice.TraceLength Slice.Transfer

def Estimates (n L num den : Nat) : Prop :=
  0 < den ∧ L * den ≤ 2^n * num ∧ num ≤ 2^n * L * den

theorem early {n s N : Nat} (slack : n+2 ≤ s) (fast : N ≤ 2^s) :
    2^n * (2 * max N 1 + 1) < 2^(2*s) := by
  have h : 2 ≤ 2^s := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s by omega)
  have small : 2 * max N 1 + 1 < 2^(s+2) := by
    rw [Nat.pow_add]
    omega
  calc
    _ < 2^n * 2^(s+2) := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (by decide))
    _ = 2^(n+(s+2)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide) (by omega)

theorem late {n s N : Nat} (slack : n+2 ≤ s) (slow : 2^(s*s) ≤ N) :
    2^n * 2^(2*s) < 2 * max N 1 + 1 := by
  have ex : n+2*s ≤ s*s+1 := by
    by_cases h : s = 2
    · subst s
      omega
    · have := Nat.mul_le_mul_left s (show 3 ≤ s by omega)
      omega
  calc
    _ = 2^(n+2*s) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(s*s+1) := Nat.pow_le_pow_right (by decide) ex
    _ = 2 * 2^(s*s) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < 2 * max N 1 + 1 := by omega

/-- The comparison consumes only the two-sided rational estimate.
    Neither the exact first visit nor a witness is needed by the test. -/
theorem compare_estimate {n s N num den : Nat}
    (slack : n+2 ≤ s) (gap : N ≤ 2^s ∨ 2^(s*s) ≤ N)
    (est : Estimates n (2 * max N 1 + 1) num den) :
    num < 2^(2*s) * den ↔ N ≤ 2^s := by
  obtain ⟨hd,lo,hi⟩ := est
  constructor
  · intro below
    rcases gap with fast | slow
    · exact fast
    have a := Nat.mul_lt_mul_of_pos_right (late slack slow) hd
    rw [Nat.mul_assoc] at a
    exact False.elim (Nat.not_le_of_lt (Nat.lt_of_lt_of_le a lo)
      (Nat.mul_le_mul_left _ (Nat.le_of_lt below)))
  · intro fast
    exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_right (early slack fast) hd)

/-- This is conditional on extraction and realization in Transfer.Interface.
    T is the equality predicate and L is the least odd count satisfying T. -/
theorem recover {α : Type} {step : α → α} {a g : α} {T : Nat → Prop}
    {n s N L num den : Nat} (fix : step g = g) (h : Interface step a g T)
    (first : First step a g N) (slack : n+2 ≤ s) (gap : N ≤ 2^s ∨ 2^(s*s) ≤ N)
    (odd : L%2 = 1) (yes : T L) (least : ∀ j, j%2 = 1 → T j → L ≤ j)
    (est : Estimates n L num den) :
    num < 2^(2*s) * den ↔ N ≤ 2^s := by
  obtain ⟨attained,lower⟩ := exact_threshold fix h first
  have eq := Nat.le_antisymm (least _ (by omega) attained) (lower L odd yes)
  rw [eq] at est
  exact compare_estimate slack gap est

end Slice.Gap
