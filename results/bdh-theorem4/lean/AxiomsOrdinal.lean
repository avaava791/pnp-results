import BDHOrdinal

namespace PNPProvability.OrdinalChecks
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment ONote
open FFL.FirstOrder.Arithmetic.OrdinalNotation

/- These declarations require the exact conclusions without a majorization
   hypothesis, any postulated totality theorem or an external premise on SAT. -/
example : ∀ o : ONote, 𝗣𝗔 ⊢ totalitySentence (fastGrowingGraph o) := WainerPA.pa_total

example : ∀ o : ONote, o.NF → DominatedInPA o := fun o _ ↦ dominated_all o

example : (PAall ⊢ ∼sentenceA) ↔
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
      ∃ N ≤ fastGrowing o k, ErrSAT2 m N := ordinal_iff

example : (PAall ⊢ ∼sentenceA) ↔
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
      ∃ N, Nat.size N ≤ fastGrowing o k ∧ ErrSAT2 m N := ordinal_length_iff

example : ((PAall ⊢ sentenceA) ∨ (PAall ⊢ ∼sentenceA)) ↔
    (∃ m, ∀ N, ¬ ErrSAT2 m N) ∨
      ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
        ∃ N, Nat.size N ≤ fastGrowing o k ∧ ErrSAT2 m N := decision_criterion

#print axioms dominated_all
-- fastGrowing_bound_of_condition is audited in AxiomsWainer.lean (not printed here, to avoid a duplicate).
#print axioms codeBound_iff_condition
#print axioms lengthBound_iff_condition
#print axioms bdh_d_iff_of
#print axioms bdh_d_iff
#print axioms bdh_d_length_iff
#print axioms ordinal_iff
#print axioms ordinal_length_iff
#print axioms decision_criterion
#print axioms undecided_criterion

#print axioms epsilon_iff
#print axioms epsilon_decision_iff

end PNPProvability.OrdinalChecks
