/-
  Modified from AlphaCentauri's OrdinalNotation/TransfiniteInduction.lean
  (Apache-2.0, see PORT.md). PA-only proof with a structural recursion
  on the literal syntax tree, not the finite-fragment height estimate.
-/
import ReverseMachine
import BDHTheorem4

namespace FFL.FirstOrder.Arithmetic.OrdinalNotation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance weaker : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance

def Progressive (P : V → Prop) : Prop :=
  ∀ γ, (γ ≠ 0 → ∀ x, P (π₂ (fundamentalSequence x γ))) → P γ

def Jump (P : V → Prop) (β : V) : Prop := ∀ γ k, P γ → P (appendTerm γ β k)

def Expressed (P : V → Prop) : Prop :=
  ∃ σ : Semisentence ℒₒᵣ 1, ∀ z, (V ⊧/![z] σ) ↔ P z

variable {P : V → Prop}

lemma Progressive.zero (h : Progressive P) : P 0 := h 0 (by simp)

def jumpFormula (σ : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 1 :=
  “β. ∀ γ k, !σ γ → ∀ s, !appendTermDef s γ β k → !σ s”

lemma jump_meaning {σ : Semisentence ℒₒᵣ 1} (hσ : ∀ z, (V ⊧/![z] σ) ↔ P z) (β : V) :
    (V ⊧/![β] (jumpFormula σ)) ↔ Jump P β := by
  simp [jumpFormula, Jump, hσ]

lemma expressed_jump (hp : Expressed P) : Expressed (Jump P) := by
  obtain ⟨σ,hσ⟩ := hp
  exact ⟨jumpFormula σ, jump_meaning hσ⟩

/-- Quantify over the prefix and the exponent inside the counter formula.
This gives a single, parameter-free formula to which full PA induction applies. -/
def counterFormula (σ : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 1 :=
  “k. ∀ β, (β ≠ 0 → ∀ x f, !fundamentalSequenceDef f x β →
    ∀ a, !pi₂Def a f → !(jumpFormula σ) a) →
    ∀ γ, !σ γ → ∀ s, !appendTermDef s γ β k → !σ s”

def Counter (P : V → Prop) (k : V) : Prop :=
  ∀ β, (β ≠ 0 → ∀ x, Jump P (π₂ (fundamentalSequence x β))) →
    ∀ γ, P γ → P (appendTerm γ β k)

lemma counter_meaning {σ : Semisentence ℒₒᵣ 1} (hσ : ∀ z, (V ⊧/![z] σ) ↔ P z) (k : V) :
    (V ⊧/![k] (counterFormula σ)) ↔ Counter P k := by
  simp [counterFormula, Counter, hσ, jump_meaning hσ]

lemma progressive_jump (hp : Expressed P) (h : Progressive P) : Progressive (Jump P) := by
  obtain ⟨σ, hσ⟩ := hp
  have aux (k : V) : Counter P k := by
    apply (counter_meaning hσ k).mp
    apply PNPProvability.model_succ_induction (counterFormula σ) _ _ k
    · apply (counter_meaning hσ _).mpr
      intro β _ γ hγ
      simpa using hγ
    · intro j ih
      apply (counter_meaning hσ _).mpr
      intro β hβ γ hγ
      have prev := (counter_meaning hσ _).mp ih β hβ γ hγ
      apply h
      intro _ x
      rw [pi₂_fundamentalSequence_appendTerm]
      rcases eq_or_ne β 0 with (rfl | hz)
      · simpa using prev
      exact hβ hz x _ _ prev
  exact fun β hβ γ k hγ ↦ aux k β hβ γ hγ

/-- Append a standard term list to a possibly nonstandard prefix. -/
noncomputable def appendNotation (γ : V) : ONote → V
  | .zero => γ
  | .oadd e n a => appendNotation (appendTerm γ ⌜e⌝ (n : ℕ)) a

lemma appendNotation_zero (α : ONote) : appendNotation (0 : V) α = ⌜α⌝ := by
  have hoadd (a : ONote) {e n : V} (hn : n ≠ 0) (γ : V) :
      appendNotation (oadd e n γ) a = oadd e n (appendNotation γ a) := by
    induction a generalizing γ with
    | zero => rfl
    | oadd e' n' a _ iha => simp [appendNotation, appendTerm_oadd hn, iha]
  induction α with
  | zero => simp [appendNotation]
  | oadd e n a _ iha => simp [appendNotation, appendTerm_zero_left, hoadd, iha]

/-- In the exponent subtree recurse with Jump P, and in the tail with P.
No uniform induction over all codes in the model is used. -/
theorem append_standard (α : ONote) (hp : Expressed P) (h : Progressive P)
    (γ : V) (hγ : P γ) : P (appendNotation γ α) := by
  induction α generalizing P γ with
  | zero => exact hγ
  | oadd e c a ihe iha =>
    have hj := progressive_jump hp h
    have he : Jump P (⌜e⌝ : V) := by
      simpa only [appendNotation_zero] using ihe (expressed_jump hp) hj 0 hj.zero
    exact iha hp h _ (he γ c hγ)

theorem progressive_standard (α : ONote) (hp : Expressed P) (h : Progressive P) :
    P (⌜α⌝ : V) := by
  simpa only [appendNotation_zero] using append_standard α hp h 0 h.zero

end FFL.FirstOrder.Arithmetic.OrdinalNotation
