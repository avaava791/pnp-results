import NC1Level

/-!
# The inductive step: discarding surplus players, and counting restrictions
-/

noncomputable section
namespace KBridge.Step
open Finset NC1 NC1.Level

variable {n : ℕ} {P P' : Type}

/-- A list published by a subfamily of the players is published by the players. -/
theorem published_of_sub (f : P' → P) (view : P → Finset (Fin n)) {Ψ : List (Fn n)}
    (h : Published (fun p => view (f p)) Ψ) : Published view Ψ := by
  induction h with
  | nil => exact .nil
  | cons p _ see ih => exact .cons (f p) ih see

/-- A function shared among a subfamily of the players is shared among the players. -/
theorem shared_of_sub [Fintype P] [Fintype P'] [DecidableEq P] (f : P' → P)
    (view : P → Finset (Fin n)) {Ψ : List (Fn n)} {g : Fn n}
    (h : Shared (fun p => view (f p)) Ψ g) : Shared view Ψ g := by
  obtain ⟨part, hs, tot⟩ := h
  refine ⟨fun p z => ∑ p' ∈ univ.filter (fun p' => f p' = p), part p' z, fun p => ?_, fun z => ?_⟩
  · refine Sees.sum _ _ fun p' hp' => ?_
    have := hs p'
    simp only at this
    rwa [(mem_filter.mp hp').2] at this
  · rw [tot z]
    exact (Finset.sum_fiberwise univ f fun p' => part p' z).symm

/-- `R`-subsets with tuples on them: at most `C(κ, R) |L|^R` index pairs. -/
theorem card_restrictions {κ : ℕ} {L : Type} [Fintype L] [DecidableEq L] [Zero L] (R : ℕ) :
    (univ.filter fun As : Finset (Fin κ) × (Fin κ → L) =>
        As.1.card = R ∧ ∀ j ∉ As.1, As.2 j = 0).card ≤
      κ.choose R * Fintype.card L ^ R := by
  classical
  let ext : (A : Finset (Fin κ)) → ({j // j ∈ A} → L) → Finset (Fin κ) × (Fin κ → L) :=
    fun A g => (A, fun j => if h : j ∈ A then g ⟨j, h⟩ else 0)
  have hsub : (univ.filter fun As : Finset (Fin κ) × (Fin κ → L) =>
      As.1.card = R ∧ ∀ j ∉ As.1, As.2 j = 0) ⊆
      (powersetCard R (univ : Finset (Fin κ))).biUnion fun A => univ.image (ext A) := by
    rintro ⟨A, s⟩ hAs
    simp only [mem_filter, mem_univ, true_and] at hAs
    refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, hAs.1⟩, ?_⟩
    refine mem_image.mpr ⟨fun j => s j.1, mem_univ _, ?_⟩
    simp only [ext, Prod.mk.injEq, true_and]
    funext j
    by_cases h : j ∈ A
    · rw [dif_pos h]
    · rw [dif_neg h, hAs.2 j h]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have : ∀ A ∈ powersetCard R (univ : Finset (Fin κ)), (univ.image (ext A)).card ≤
      Fintype.card L ^ R := by
    intro A hA
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, (mem_powersetCard.mp hA).2]
  refine (sum_le_card_nsmul _ _ _ this).trans ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end KBridge.Step
