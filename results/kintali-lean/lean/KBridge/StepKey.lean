import NC1Level

/-!
# The inductive step: keys of the first sum (lines 1003-1016)

The key of a gate `ζ'` for a matching `M` and roots `(b_S)` is
`(ζ'|_I, (ζ'|_S(X, b_S, Z))_{S ∈ M})`, `I = [κ] \ ⋃ M`. To count the broadcast, keys are stored
in a type that does not depend on the matching: the `|I|` coordinates outside the slots, then
the `|⋃ M|` evaluated coordinates, each list in a fixed order.
-/

noncomputable section
namespace KBridge.Step
open Finset

variable {α ι I B Lab Lab' : Type} [Fintype α] [DecidableEq α]

theorem key_exists (M : ι → Finset (Finset α))
    (disj : ∀ k, ∀ A ∈ M k, ∀ A' ∈ M k, A ≠ A' → Disjoint A A')
    (c₁ c₂ : ℕ) (hc₁ : ∀ k, (univ \ (M k).biUnion id).card = c₁)
    (hc₂ : ∀ k, ((M k).biUnion id).card = c₂)
    (ζ : I → α → Lab) (proj : Lab → B → Lab') :
    ∃ key : (k : ι) → ({A // A ∈ M k} → B) → I → (Fin c₁ → Lab) × (Fin c₂ → Lab'),
      ∀ k b i t, key k b i = key k b t ↔
        ((∀ j ∈ univ \ (M k).biUnion id, ζ i j = ζ t j) ∧
          ∀ A : {A // A ∈ M k}, ∀ j ∈ A.1, proj (ζ t j) (b A) = proj (ζ i j) (b A)) := by
  classical
  let eC : (k : ι) → Fin c₁ ≃ {j // j ∈ univ \ (M k).biUnion id} := fun k =>
    ((univ \ (M k).biUnion id).equivFinOfCardEq (hc₁ k)).symm
  let eU : (k : ι) → Fin c₂ ≃ {j // j ∈ (M k).biUnion id} := fun k =>
    (((M k).biUnion id).equivFinOfCardEq (hc₂ k)).symm
  have slot : ∀ k (j : {j // j ∈ (M k).biUnion id}), ∃ A : {A // A ∈ M k}, j.1 ∈ A.1 := by
    intro k j
    obtain ⟨A, hA, hj⟩ := mem_biUnion.mp j.2
    exact ⟨⟨A, hA⟩, hj⟩
  choose sl hsl using slot
  have sl_eq : ∀ k (j : {j // j ∈ (M k).biUnion id}) (A : {A // A ∈ M k}), j.1 ∈ A.1 →
      sl k j = A := by
    intro k j A hA
    by_contra hne
    have hne' : (sl k j).1 ≠ A.1 := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (disj k _ (sl k j).2 _ A.2 hne') (hsl k j) hA
  refine ⟨fun k b i => (fun r => ζ i (eC k r).1,
    fun r => proj (ζ i (eU k r).1) (b (sl k (eU k r)))), fun k b i t => ?_⟩
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine ⟨fun j hj => ?_, fun A j hj => ?_⟩
    · have := congrFun h1 ((eC k).symm ⟨j, hj⟩)
      simpa using this
    · have hjU : j ∈ (M k).biUnion id := mem_biUnion.mpr ⟨A.1, A.2, hj⟩
      have := congrFun h2 ((eU k).symm ⟨j, hjU⟩)
      simp only [Equiv.apply_symm_apply] at this
      rw [sl_eq k ⟨j, hjU⟩ A hj] at this
      exact this.symm
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun r => h1 _ (eC k r).2) (funext fun r => ?_)
    exact (h2 (sl k (eU k r)) (eU k r).1 (hsl k (eU k r))).symm

/-- The sizes in the paper: `R` disjoint slots of size `R` in `[κ]`, `κ = R² + R - 1`, cover
`R²` coordinates and leave `R - 1`. -/
theorem card_union (M : Finset (Finset α)) (R : ℕ) (hM : M.card = R)
    (hA : ∀ A ∈ M, A.card = R) (disj : ∀ A ∈ M, ∀ A' ∈ M, A ≠ A' → Disjoint A A') :
    (M.biUnion id).card = R * R := by
  have e : M.biUnion id = M.biUnion fun A => A := rfl
  rw [e, card_biUnion (fun A hA A' hA' h => disj A hA A' hA' h)]
  rw [Finset.sum_congr rfl hA, sum_const, hM, smul_eq_mul]

theorem card_compl (M : Finset (Finset α)) (R : ℕ) (hκ : Fintype.card α = R ^ 2 + R - 1)
    (hM : M.card = R) (hA : ∀ A ∈ M, A.card = R)
    (disj : ∀ A ∈ M, ∀ A' ∈ M, A ≠ A' → Disjoint A A') :
    (univ \ M.biUnion id).card = R - 1 := by
  rw [card_sdiff, inter_univ, card_univ, hκ, card_union M R hM hA disj]
  rcases Nat.eq_zero_or_pos R with h | h
  · subst h; simp
  · have : R ^ 2 = R * R := sq R
    omega

end KBridge.Step
