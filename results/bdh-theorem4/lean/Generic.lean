/-
  The PA + true Π₁ criteria for a general primitive recursive checker.
  Applying these theorems to a particular machine enumeration requires
  a proof of h for that enumeration.
-/
import BitBounds

namespace MultiBridge
open PNPProvability FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

variable (fail : ℕ → PNP.Formula → Prop)
variable (h : PrimrecPred fun p : ℕ × ℕ => Errors fail p.1 p.2)

theorem models :
    (ℕ↓[ℒₒᵣ] ⊧ sentenceAOf (Errors fail) h) ↔ ∃ m, ∀ N, ¬ Errors fail m N :=
  models_sentenceAOf_iff (Errors fail) h

theorem positive :
    (PAall ⊢ sentenceAOf (Errors fail) h) ↔ ∃ m, ∀ N, ¬ Errors fail m N :=
  infinite_iff.trans ⟨fun p ↦ (models fail h).mp p.sound, bdh_a_of (Errors fail) h⟩

/-- Use the same Σ₁ graph on both sides, including in nonstandard models. -/
private theorem complement :
    (PAall ⊢ ∼sentenceAOf (Errors fail) h) ↔ (PAall ⊢ sentenceDOf (Errors fail) h) := by
  have l : 𝗣𝗔 ⊢ (∼sentenceAOf (Errors fail) h 🡒 sentenceDOf (Errors fail) h) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    simp [sentenceAOf, sentenceDOf, models_iff]
  have r : 𝗣𝗔 ⊢ (sentenceDOf (Errors fail) h 🡒 ∼sentenceAOf (Errors fail) h) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    simp [sentenceAOf, sentenceDOf, models_iff]
  exact ⟨fun p ↦ wk (Set.subset_union_left) l ⨀ p,
         fun p ↦ wk (Set.subset_union_left) r ⨀ p⟩

theorem negative :
    (PAall ⊢ ∼sentenceAOf (Errors fail) h) ↔ BDHCondition (BitErrors fail) :=
  (complement fail h).trans
    (infinite_iff.trans ((bdh_b_of (Errors fail) h).trans (transfer fail)))

/-- Sufficiency of a single Wainer level for the lengths of actual input words. -/
theorem reverse :
    Envelope fail → (PAall ⊢ ∼sentenceAOf (Errors fail) h) :=
  fun he ↦ (negative fail h).mpr (condition_of_codeBound ((envelope_iff fail).mp he))

end MultiBridge
