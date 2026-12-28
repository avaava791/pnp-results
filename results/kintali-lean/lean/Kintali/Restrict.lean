import Kintali.Basic

/-!
# Restricting an exposing map to sub-inputs

"First take the padded arrays to consist of independent bits and specialize the padding to
zero at the end": a bilinear map that is `γ`-exposing stays `γ`-exposing when the inputs are
restricted to subsets of the coordinates (the rest set to zero).
-/

noncomputable section
namespace Kintali
open Finset

variable {I J O I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- The bilinear map with coefficients `c`. -/
def bil (c : O → I → J → Bit) (x : I → Bit) (y : J → Bit) (o : O) : Bit :=
  ∑ i, ∑ j, c o i j * x i * y j

theorem sum_extend' {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (x : α → Bit)
    (f : β → Bit) : ∑ c, f c * Function.extend e x 0 c = ∑ a, f (e a) * x a := by
  refine (Fintype.sum_of_injective e e.injective _ _ (fun c hc => ?_) (fun a => ?_)).symm
  · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hc ⟨a, ha⟩, Pi.zero_apply, mul_zero]
  · rw [e.injective.extend_apply]

theorem bil_extend (c : O → I → J → Bit) (eI : I' ↪ I) (eJ : J' ↪ J) (x : I' → Bit)
    (y : J' → Bit) (o : O) :
    bil c (Function.extend eI x 0) (Function.extend eJ y 0) o =
      bil (fun o i j => c o (eI i) (eJ j)) x y o := by
  unfold bil
  calc ∑ i, ∑ j, c o i j * Function.extend eI x 0 i * Function.extend eJ y 0 j
      = ∑ i, (∑ j', c o i (eJ j') * y j') * Function.extend eI x 0 i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_extend' eJ y (fun j => c o i j * Function.extend eI x 0 i), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i', (∑ j', c o (eI i') (eJ j') * y j') * x i' :=
        sum_extend' eI x (fun i => ∑ j', c o i (eJ j') * y j')
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq J] [DecidableEq J']

/-- **Restriction preserves exposure.** -/
theorem exposing_restrict (c : O → I → J → Bit) (eI : I' ↪ I) (eJ : J' ↪ J) (γ : ℕ)
    (h : Exposing (bil c) γ) : Exposing (bil (fun o i j => c o (eI i) (eJ j))) γ := by
  classical
  let π : Free I' J' O → Free I J O := fun ω =>
    (Function.extend eI ω.1 0, Function.extend eJ ω.2.1 0, ω.2.2)
  -- visible functions pull back to visible functions
  have hvis : ∀ φ ∈ Vis (bil c), φ ∘ π ∈ Vis (bil (fun o i j => c o (eI i) (eJ j))) := by
    rintro φ ⟨f, hf⟩
    refine ⟨fun p => f (Function.extend eJ p.1 0, p.2), fun ω => ?_⟩
    simp only [Function.comp, hf, π]
    congr 2
    funext o
    simp only [Pi.add_apply, fW, fX, fY]
    rw [bil_extend]
  -- low-degree functions pull back to low-degree functions
  have hlow : ∀ d, ∀ φ ∈ Low I J O d, φ ∘ π ∈ Low I' J' O d := by
    intro d φ hφ
    induction hφ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨φ₀, ⟨f, hf⟩, T, hT, rfl⟩ := hψ
      by_cases hTr : ∀ t ∈ T, ∃ t', eJ t' = t
      · have e : (φ₀ * mono fY T) ∘ π =
            (fun ω : Free I' J' O => f (Function.extend eI ω.1 0, ω.2.2)) *
              mono fY (T.preimage eJ eJ.injective.injOn) := by
          funext ω
          simp only [Function.comp, Pi.mul_apply, hf, mono, π, fY]
          congr 1
          rw [← Finset.prod_preimage eJ T (eJ.injective.injOn) _
            (fun t ht hnot => absurd (hTr t ht) (by simpa using hnot))]
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [eJ.injective.extend_apply]
        rw [e]
        refine Poly.gen ⟨fun p => f (Function.extend eI p.1 0, p.2), fun _ => rfl⟩ ?_
        exact (Finset.card_le_card_of_injOn eJ (fun a ha => Finset.mem_preimage.mp ha) eJ.injective.injOn).trans hT
      · push Not at hTr
        obtain ⟨t, ht, hnot⟩ := hTr
        have e : (φ₀ * mono fY T) ∘ π = 0 := by
          funext ω
          simp only [Function.comp, Pi.mul_apply, mono, π, Pi.zero_apply, fY]
          rw [Finset.prod_eq_zero ht, mul_zero]
          rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hnot a ha), Pi.zero_apply]
        rw [e]; exact Submodule.zero_mem _
    | zero => exact Submodule.zero_mem _
    | add a a' _ _ ha ha' => exact Submodule.add_mem _ ha ha'
    | smul k a _ ha => exact Submodule.smul_mem _ k ha
  intro i S hS
  have hmap := h (eI i) (S.map eJ) (by rw [Finset.card_map, hS])
  obtain ⟨v, hv, l, hl, hvl⟩ := Submodule.mem_sup.mp hmap
  have e : (fun ω : Free I' J' O => ω.1 i) * mono fY S =
      ((fun ω : Free I J O => ω.1 (eI i)) * mono fY (S.map eJ)) ∘ π := by
    funext ω
    simp only [Function.comp, Pi.mul_apply, mono, π, Finset.prod_map, fY]
    rw [eI.injective.extend_apply]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [eJ.injective.extend_apply]
  rw [e, ← hvl]
  exact Submodule.add_mem_sup (hvis v hv) (hlow _ l hl)

end Kintali
