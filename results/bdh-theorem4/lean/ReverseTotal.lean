/-
  Adapted for Lean 4.34.0 from AlphaCentauri, ProvablyTotal/FastGrowing.lean
  (Apache-2.0, see PORT.md). PA specialization with an explicit graph, full
  functionality in PA, and standard semantics at each fixed syntax tree.
-/
import ReverseInduction
import BDHMain

namespace FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace OrdinalNotation.FastGrowing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance weaker : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance

/-- `Returns γ` states that the machine started from any stack `⟪γ, k⟫ ∷ r` and argument `x`
reaches the stack `r`. -/
def Returns (γ : V) : Prop := ∀ k r x : V, ∃ y, Reaches ⟪⟪γ, k⟫ ∷ r, x⟫ ⟪r, y⟫

def returnsFormula : Semisentence ℒₒᵣ 1 :=
  “γ. ∀ k r x, ∃ y, ∃ p, !pairDef p γ k ∧ ∃ q, !adjoinDef q p r ∧ ∃ s, !pairDef s q x ∧
    ∃ t, !pairDef t r y ∧ ∃ n, !fastGrowingRunDef t s n”

lemma returns_expressed : Expressed (Returns : V → Prop) := by
  refine ⟨returnsFormula, fun z ↦ ?_⟩
  simp [returnsFormula, Returns, Reaches, eq_comm]

variable {γ x : V}

lemma exists_reaches_of_returns (l r : V) : (γ ≠ 0 → Returns (π₂ (fundamentalSequence x γ))) →
    ∃ y, Reaches ⟪⟪γ, l + 1⟫ ∷ r, x⟫ ⟪⟪γ, l⟫ ∷ r, y⟫ := by
  intro h
  rcases eq_or_ne γ 0 with (rfl | hγ)
  · use x + 1
    apply Reaches.of_step
    rw [step_of_zero (fundamentalSequence_zero x)]
  obtain ⟨y, hy⟩ := h hγ (if π₁ (fundamentalSequence x γ) = 1 then x else 1) (⟪γ, l⟫ ∷ r) x
  use y
  apply Reaches.of_step
  simpa [step, stepAdjoin, pi₁_fundamentalSequence_eq_zero_iff, hγ] using hy

lemma progressive_returns : Progressive (Returns : V → Prop) := by
  intro γ hb k r x
  have key (j : V) : j ≤ k → ∃ i y, i + j = k ∧ Reaches ⟪⟪γ, k⟫ ∷ r, x⟫ ⟪⟪γ, i⟫ ∷ r, y⟫ := by
    induction j using ISigma1.sigma1_succ_induction
    · unfold Reaches
      definability
    case zero =>
      intro _
      use k, x
      simpa using Reaches.refl _
    case succ j ih =>
      intro hj
      obtain ⟨i, y, hij, hy⟩ := ih (le_trans (by simp) hj)
      obtain ⟨l, rfl⟩ := (zero_or_succ i).resolve_left (by rintro rfl; simp [← hij] at hj)
      obtain ⟨y', hy'⟩ := exists_reaches_of_returns l r (fun hγ ↦ hb hγ y)
      use l, y'
      constructor
      · rw [← hij]
        grind
      · exact hy.trans hy'
  obtain ⟨i, y, hi, hy⟩ := key k le_rfl
  obtain rfl : i = 0 := by simpa using hi
  use y
  exact hy.trans (Reaches.of_step (by simpa using Reaches.refl _))

theorem standard_returns (o : ONote) : Returns (⌜o⌝ : V) :=
  progressive_standard o returns_expressed progressive_returns

end OrdinalNotation.FastGrowing
end FFL.FirstOrder.Arithmetic

namespace PNPProvability.WainerPA
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)
open FFL.FirstOrder.Arithmetic.OrdinalNotation

lemma graph_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (o : ONote) (w : Fin 2 → V) :
    (fastGrowingGraph o).val.Evalb w ↔ FastGrowing (⌜o⌝ : V) (w 1) (w 0) := by
  rw [fastGrowingGraph, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      fastGrowing_defined.iff]
  simp [quote_def, numeral_eq_natCast]

lemma graph_standard (o : ONote) (w : Fin 2 → ℕ) :
    (fastGrowingGraph o).val.Evalb w ↔ w 0 = ONote.fastGrowing o (w 1) := by
  rw [graph_eval]
  simpa using (fastGrowing_quote_iff (V := ℕ) o (w 1) (y := w 0))

/-- One object-PA proof for each fixed external notation. -/
theorem functional (o : ONote) : ArithmeticTheory.ProvablyFunctionalVia 𝗣𝗔
    (fun w : Fin 1 → ℕ ↦ ONote.fastGrowing o (w 0)) (fastGrowingGraph o) := by
  refine ArithmeticTheory.ProvablyFunctionalVia.of_models (.mk (graph_standard o)) ?_
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have h (x : V) : ∃ y, FastGrowing (⌜o⌝ : V) x y :=
    FastGrowing.standard_returns o 1 0 x
  choose f hf using h
  refine ⟨fun v ↦ f (v 0), .mk fun w ↦ ?_⟩
  rw [graph_eval]
  change FastGrowing (⌜o⌝ : V) (w 1) (w 0) ↔ w 0 = f (w 1)
  exact ⟨fun hw ↦ hw.unique (hf _), fun e ↦ e.symm ▸ hf _⟩

theorem pa_total (o : ONote) : 𝗣𝗔 ⊢ totalitySentence (fastGrowingGraph o) :=
  (functional o).total

theorem provably_total (o : ONote) : ArithmeticTheory.ProvablyTotal 𝗣𝗔
    (fun w : Fin 1 → ℕ ↦ ONote.fastGrowing o (w 0)) :=
  ⟨fastGrowingGraph o, (functional o).toProvablyTotalVia⟩

end PNPProvability.WainerPA
