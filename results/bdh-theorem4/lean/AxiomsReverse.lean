import EpsilonLevels

namespace PNPProvability.OrdinalChecks
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment ONote
open FFL.FirstOrder.Arithmetic.OrdinalNotation

/- These declarations require the exact conclusions without a majorization
   hypothesis, any postulated totality theorem or an external premise on SAT. -/
example : ∀ o : ONote, 𝗣𝗔 ⊢ totalitySentence (fastGrowingGraph o) := WainerPA.pa_total

example : (∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
     ∃ N, Nat.size N ≤ fastGrowing o k ∧ ErrSAT2 m N) → (PAall ⊢ ∼sentenceA) := allPA_reverse

#print axioms CourseOfValues.Construction.result_eq
#print axioms fundamentalSequence_quote
#print axioms pi₂_fundamentalSequence_appendTerm
#print axioms fastGrowing_quote_iff
#print axioms progressive_jump
#print axioms append_standard
#print axioms progressive_standard
#print axioms FastGrowing.progressive_returns
#print axioms FastGrowing.standard_returns
#print axioms WainerPA.graph_standard
#print axioms WainerPA.functional
#print axioms WainerPA.pa_total
#print axioms WainerPA.provably_total
#print axioms condition_of_codeBound
#print axioms condition_of_length_level
#print axioms condition_of_lengthBound
#print axioms bdh_d_reverse
#print axioms bdh_d_length_reverse
#print axioms allPA_reverse

#print axioms WainerPA.notationFor_spec
#print axioms WainerPA.notationFor_repr
#print axioms WainerPA.level_total
#print axioms WainerPA.length_index
#print axioms WainerPA.reverse_index

end PNPProvability.OrdinalChecks
