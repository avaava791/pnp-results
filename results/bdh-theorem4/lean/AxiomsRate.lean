import ErrorRate

namespace PNPProvability.RateChecks
open FFL FFL.FirstOrder FFL.Entailment ClockBridge Rate WainerPA Filter

-- Check the deployed statements against explicit quantifiers.
example : CorrectMachine ↔ ∃ (T : TM.Table) (t : ℕ → ℕ),
    (∃ d : ℕ, t ≤ᶠ[atTop] (· ^ d)) ∧
    ∀ N, TM.run T (t (Nat.size N)) (TM.inputTape N) = some (answer N) :=
  correct_iff_poly

example (m N : ℕ) : LogError m N ↔
    TM.run (Denumerable.ofNat TM.Table m.unpair.1) (N.size ^ m.size + m.size)
      (TM.inputTape N) ≠ some (answer N) := by
  unfold LogError ErrSAT2 clockedRun logIndex
  rw [Nat.unpair_pair]
  rfl

-- Fix the ordinary Mathlib order on the extended naturals, including ∞.
example (k b : ℕ) : @LE.le (WithTop ℕ) WithTop.instLE (rate ErrSAT2 k) (WithTop.some b) ↔
    ∀ m ≤ k, ∃ N, Nat.size N ≤ b ∧ ErrSAT2 m N := rate_le _ _ _

example : ((PAall ⊢ sentenceA) ∨ (PAall ⊢ ∼sentenceA)) ↔
    WithinPoly ∨ (∃ a : Index, ∃ M : ℕ, ∀ k ≥ M,
      @LE.le (WithTop ℕ) WithTop.instLE (rate LogError k) (WithTop.some (level a k))) :=
  decision_rate

#print axioms clock_cofinal
#print axioms fuel_poly
#print axioms run_mono
#print axioms correct_iff_poly
#print axioms actual_decision
#print axioms fuel_mono
#print axioms reindex
#print axioms logIndex_pr
#print axioms inflate_pr
#print axioms log_error_pr
#print axioms inflated_dominates
#print axioms inflated_error
#print axioms correct_log_iff
#print axioms condition_log_iff
#print axioms negative_log_iff
#print axioms positive_log_iff
#print axioms length_log_iff
#print axioms first_le
#print axioms rate_le
#print axioms rate_top
#print axioms dominated_iff
#print axioms negative_rate
#print axioms positive_rate
#print axioms negative_rate_log
#print axioms decision_rate
#print axioms independent_rate

end PNPProvability.RateChecks
