import MultiFull

open PNPProvability MultiBridge FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
example : (PAall ⊢ ∼multiA) ↔
    ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k, ∃ φ : PNP.Formula,
      (PNP.encodeCNF φ).length ≤ WainerPA.level a k ∧
      ¬ ok (result (desc m) (PNP.encodeCNF φ)) (PNP.satBit φ) := negative_multi

#print axioms MultiBridge.negative_iff_envelope
#print axioms MultiBridge.negative_multi
#print axioms MultiBridge.decided_multi
#print axioms MultiBridge.independent_multi
