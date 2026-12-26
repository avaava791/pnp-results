/-
  Endpoint checks for BDH Theorem 4(d), forward direction only.
  Both routes use the corrected input decoder. No additional axiom or option.
-/
import WainerBridge

namespace PNPProvability.WainerRecheck
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment ONote

/-- Discharge the explicit Wainer argument of bdh_d' with the pinned theorem. -/
theorem via_upstream (h : PA1Provable sentenceD) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k,
      ∃ N ≤ fastGrowing o k, ErrSAT2 m N :=
  bdh_d' GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing h

/-- Force the same type for the version that imports the upstream result. -/
example (h : PA1Provable sentenceD) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k,
      ∃ N ≤ fastGrowing o k, ErrSAT2 m N :=
  bdh_d h

/-- Expose the target of WainerBridge without the OrdinalEnvelope abbreviation. -/
theorem via_bridge (h : PAall ⊢ ∼sentenceA) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k,
      ∃ N ≤ fastGrowing o k, ErrSAT2 m N :=
  ordinal_forward h

#print axioms via_upstream
#print axioms via_bridge
end PNPProvability.WainerRecheck
