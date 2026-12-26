import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer

/-!
# Covering by weight bands (a combinatorial lemma, no circuits)

Split the weight range `[0, ℓ]` of a block of length `ℓ` into bands `j = 0, 1, …, T` of width `D`
(`T = ℓ / D`, natural-number division). Band `j` covers weights `[j D, j D + bandWidth ℓ D j]`
where `bandWidth ℓ D j = min (D - 1) (ℓ - j D)`.

From the monotone band functions `b_j = bandEval false true (j D) (j D + bandWidth ℓ D j + 1) h`
(`false` below the band, `h` inside, `true` above) and the negations of the thresholds
`t_{j+1} = [w ≥ (j + 1) D]`, the original function is

  `h y = (∃ j < T, b_j y ∧ ¬ t_{j+1} y) ∨ b_T y`

(`bands_cover`). Only the `T = ℓ / D` thresholds with `j < T` need to be negated (the last band
needs none).
-/

open Cslib Cslib.BitString Cslib.Circuits.Boolean.MarkovFischer

namespace M4bT3poly

/-- The width of band `j` minus one (band `j` covers weights `j D` to `j D + bandWidth ℓ D j`). -/
def bandWidth (ℓ D j : ℕ) : ℕ := min (D - 1) (ℓ - j * D)

theorem bands_cover {ℓ D : ℕ} (hD : 1 ≤ D) (h : BitString ℓ → Bool) (y : BitString ℓ) :
    (decide (∃ j : Fin (ℓ / D),
        bandEval false true (↑j * D) (↑j * D + bandWidth ℓ D ↑j + 1) h y = true ∧
          ¬ ((↑j + 1) * D ≤ weight y)) ||
      bandEval false true (ℓ / D * D) (ℓ / D * D + bandWidth ℓ D (ℓ / D) + 1) h y) = h y := by
  have hw : weight y ≤ ℓ := weight_le_length y
  set w := weight y with hwdef
  set T := ℓ / D with hT
  set q := w / D with hq
  have hqT : q ≤ T := Nat.div_le_div_right hw
  have hqw : q * D ≤ w := Nat.div_mul_le_self w D
  have hwq : w < q * D + D := by
    have h1 := Nat.div_add_mod w D
    have h2 := Nat.mod_lt w (by omega : 0 < D)
    have h3 : D * (w / D) = q * D := by rw [hq, Nat.mul_comm]
    omega
  have hTl : T * D ≤ ℓ := Nat.div_mul_le_self ℓ D
  have hsucc : ∀ j : ℕ, (j + 1) * D = j * D + D := fun j => by ring
  rcases Nat.lt_or_ge q T with hlt | hge
  · -- the weight lies in a band `q < T`
    have hqT' : (q + 1) * D ≤ T * D := Nat.mul_le_mul_right D hlt
    have hband_T : bandEval false true (T * D) (T * D + bandWidth ℓ D T + 1) h y = false := by
      apply bandEval_of_weight_lt
      rw [hsucc] at hqT'
      omega
    have hin : w < q * D + bandWidth ℓ D q + 1 := by
      unfold bandWidth
      rw [hsucc] at hqT'
      omega
    have key : (∃ j : Fin T,
        bandEval false true (↑j * D) (↑j * D + bandWidth ℓ D ↑j + 1) h y = true ∧
          ¬ ((↑j + 1) * D ≤ w)) ↔ h y = true := by
      constructor
      · rintro ⟨j, hj1, hj2⟩
        have hjq : (j : ℕ) = q := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hl | hg
          · exact hj2 ((Nat.mul_le_mul_right D (by omega : (j : ℕ) + 1 ≤ q)).trans hqw)
          · have h1 : (q + 1) * D ≤ (j : ℕ) * D := Nat.mul_le_mul_right D (by omega)
            rw [hsucc] at h1
            have h2 : w < (j : ℕ) * D := by omega
            rw [bandEval_of_weight_lt false true h h2] at hj1
            exact Bool.false_ne_true hj1
        rw [hjq, bandEval_of_le_of_lt false true h hqw hin] at hj1
        exact hj1
      · intro hy
        refine ⟨⟨q, hlt⟩, ?_, ?_⟩
        · rw [bandEval_of_le_of_lt false true h hqw hin]; exact hy
        · show ¬ ((q + 1) * D ≤ w)
          rw [hsucc]; omega
    rw [hband_T, Bool.or_false]
    cases hy : h y
    · exact decide_eq_false fun hex => by rw [key] at hex; rw [hy] at hex; exact absurd hex (by simp)
    · exact decide_eq_true (key.mpr hy)
  · -- the weight lies in the last band `T`
    have hqT2 : q = T := le_antisymm hqT hge
    have hnone : ¬ ∃ j : Fin T,
        bandEval false true (↑j * D) (↑j * D + bandWidth ℓ D ↑j + 1) h y = true ∧
          ¬ ((↑j + 1) * D ≤ w) := by
      rintro ⟨j, -, hj2⟩
      apply hj2
      have h1 : ((j : ℕ) + 1) * D ≤ T * D := Nat.mul_le_mul_right D (by omega)
      have h2 : T * D ≤ w := hqT2 ▸ hqw
      exact h1.trans h2
    have hlo : T * D ≤ w := hqT2 ▸ hqw
    have hhi : w < T * D + bandWidth ℓ D T + 1 := by
      unfold bandWidth
      rw [← hqT2] at hTl ⊢
      omega
    rw [decide_eq_false hnone, Bool.false_or, bandEval_of_le_of_lt false true h hlo hhi]

end M4bT3poly
