import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# A polylogarithm is eventually at most N

Used for the size bound of the polylog statement: for constants `C` and `k`, for all sufficiently
large `N`, `C * ((Nat.log 2 N) ^ k + 1) ^ 2 ≤ N`.

From `L ^ (2 k) / 2 ^ L → 0` (Mathlib's `tendsto_pow_const_div_const_pow_of_one_lt`) we get
`4 C L ^ (2 k) ≤ 2 ^ L` for large `L`; with `L = Nat.log 2 N` we have `2 ^ L ≤ N`.
-/

namespace M4bT3poly

theorem eventually_polylog_le (k C : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, C * ((Nat.log 2 N) ^ k + 1) ^ 2 ≤ N := by
  have h1 : ∀ᶠ L : ℕ in Filter.atTop, (C : ℝ) * 4 * (L : ℝ) ^ (2 * k) ≤ 2 ^ L := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * k) (r := (2 : ℝ)) (by norm_num)
    have hpos : (0 : ℝ) < 1 / ((C : ℝ) * 4 + 1) := by positivity
    filter_upwards [ht.eventually_lt_const hpos] with L hL
    have h2L : (0 : ℝ) < 2 ^ L := by positivity
    have hC : (0 : ℝ) < (C : ℝ) * 4 + 1 := by positivity
    rw [div_lt_div_iff₀ h2L hC, one_mul] at hL
    have hLk : (0 : ℝ) ≤ (L : ℝ) ^ (2 * k) := by positivity
    nlinarith
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp h1
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (L₀ + 1), fun N hN => ?_⟩
  have hN0 : N ≠ 0 := by
    have : 0 < 2 ^ (L₀ + 1) := by positivity
    omega
  set L := Nat.log 2 N with hLdef
  have hLL : L₀ + 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) hN
  have hP := hL₀ L (by omega)
  have h2 : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN0
  have hLk : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
  have h3 : (L ^ k + 1) ^ 2 ≤ 4 * L ^ (2 * k) := by
    rw [pow_mul']
    nlinarith
  have hP' : C * 4 * L ^ (2 * k) ≤ 2 ^ L := by exact_mod_cast hP
  calc C * (L ^ k + 1) ^ 2 ≤ C * (4 * L ^ (2 * k)) := Nat.mul_le_mul_left C h3
    _ = C * 4 * L ^ (2 * k) := by ring
    _ ≤ 2 ^ L := hP'
    _ ≤ N := h2

end M4bT3poly
