/- The full implication from negative provability uses GoodsteinPA's
   Wainer theorem, instantiated without additional assumptions. -/
import MultiLight
import GenericFull

namespace MultiBridge
open PNPProvability FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

theorem negative_multi : (PAall ⊢ ∼multiA) ↔
    ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k, ∃ φ : PNP.Formula,
      (PNP.encodeCNF φ).length ≤ WainerPA.level a k ∧ fail m φ :=
  negative_iff_envelope fail fail_pr

theorem decided_multi :
    ((PAall ⊢ multiA) ∨ (PAall ⊢ ∼multiA)) ↔ PNP.Statement ∨ Envelope fail :=
  or_congr positive_multi negative_multi

theorem independent_multi :
    (¬ (PAall ⊢ multiA) ∧ ¬ (PAall ⊢ ∼multiA)) ↔
      (∀ m, ∃ φ, fail m φ) ∧
      ∀ a : WainerPA.Index, ∀ M : ℕ, ∃ k ≥ M, ∃ m ≤ k, ∀ φ : PNP.Formula,
        (PNP.encodeCNF φ).length ≤ WainerPA.level a k → ¬ fail m φ := by
  rw [positive_multi, catalogue_exact, negative_multi]
  push Not
  rfl

end MultiBridge
