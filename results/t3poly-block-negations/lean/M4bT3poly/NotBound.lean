import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Bounding the number of NOT gates (a real inequality)

Take the band width `D = Nat.log (m + 1) N + 1`, so `(m + 1) ^ (D - 1) ≤ N < (m + 1) ^ D`.
At most `N / D` thresholds are negated, so the circuit has at most `Nat.clog 2 (N / D + 1)` NOT
gates. We show that this number is at most `log₂ N − log₂ log₂ N + log₂ log₂ m + 3` for all
`N ≥ 2` and `m ≥ 2` (not only asymptotically).

Proof: with `c = ⌈log₂ (N / D + 1)⌉ ≥ 1` (natural-number division), `2 ^ (c - 1) ≤ N / D`, hence
`2 ^ (c - 1) D ≤ N`. From `N < (m + 1) ^ D`, `log₂ N < D log₂ (m + 1)`. Together,
`2 ^ (c - 1) log₂ N < N log₂ (m + 1)`. Take logarithms and use
`log₂ log₂ (m + 1) ≤ log₂ log₂ m + 2`, which follows from `m + 1 ≤ m ^ 4`.
-/

namespace M4bT3poly

theorem not_bound (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) :
    (Nat.clog 2 (N / (Nat.log (m + 1) N + 1) + 1) : ℝ) ≤
      Real.logb 2 N - Real.logb 2 (Real.logb 2 N) + Real.logb 2 (Real.logb 2 m) + 3 := by
  set D := Nat.log (m + 1) N + 1 with hD
  set Q := N / D with hQ
  set c := Nat.clog 2 (Q + 1) with hc
  have hDN : D ≤ N := by
    have := Nat.log_lt_self (m + 1) (by omega : N ≠ 0)
    omega
  have hDpos : 0 < D := by omega
  have hQ1 : 1 ≤ Q := (Nat.le_div_iff_mul_le hDpos).mpr (by omega)
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (Q + 1)
    rw [← hc, hc0, pow_zero] at this
    omega
  have h2c : 2 ^ (c - 1) ≤ Q := by
    have := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < Q + 1)
    rw [← hc, Nat.pred_eq_sub_one] at this
    omega
  have hQD : Q * D ≤ N := Nat.div_mul_le_self N D
  have hNlt : N < (m + 1) ^ D := Nat.lt_pow_succ_log_self (by omega) N
  -- move to the reals
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set L := Real.logb 2 N with hL
  set u := Real.logb 2 ((m : ℝ) + 1) with hu
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hNr
  have hu0 : 0 < u := Real.logb_pos (by norm_num) (by linarith)
  have hlogm : 1 ≤ Real.logb 2 m := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hmr
  -- (1) 2 ^ (c - 1) * D ≤ N
  have h1 : (2 : ℝ) ^ (c - 1) * D ≤ N := by
    have : 2 ^ (c - 1) * D ≤ N := (Nat.mul_le_mul_right D h2c).trans hQD
    exact_mod_cast this
  -- (2) L < D * u
  have h2 : L < D * u := by
    have hlt : (N : ℝ) < ((m : ℝ) + 1) ^ D := by exact_mod_cast hNlt
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by linarith) hlt
    rwa [Real.logb_pow] at this
  -- (3) 2 ^ (c - 1) * L < N * u
  have hpow : (0 : ℝ) < 2 ^ (c - 1) := by positivity
  have h3 : (2 : ℝ) ^ (c - 1) * L < N * u := by
    calc (2 : ℝ) ^ (c - 1) * L < 2 ^ (c - 1) * (D * u) := mul_lt_mul_of_pos_left h2 hpow
      _ = (2 ^ (c - 1) * D) * u := by ring
      _ ≤ N * u := mul_le_mul_of_nonneg_right h1 hu0.le
  -- (4) take logarithms
  have h4 : Real.logb 2 ((2 : ℝ) ^ (c - 1) * L) < Real.logb 2 (N * u) :=
    Real.logb_lt_logb (by norm_num) (by positivity) h3
  have hL0 : (0 : ℝ) < L := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  rw [Real.logb_mul (by positivity) hL0.ne', Real.logb_mul hN0.ne' hu0.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h4
  -- (5) log₂ u ≤ log₂ log₂ m + 2
  have h5 : Real.logb 2 u ≤ Real.logb 2 (Real.logb 2 m) + 2 := by
    have hA : (m : ℝ) + 1 ≤ m * m := by nlinarith
    have hA1 : (1 : ℝ) ≤ m * m := by nlinarith
    have hm4 : (m : ℝ) + 1 ≤ (m : ℝ) ^ 4 :=
      calc (m : ℝ) + 1 ≤ m * m := hA
        _ = (m * m) * 1 := by ring
        _ ≤ (m * m) * (m * m) := by gcongr
        _ = (m : ℝ) ^ 4 := by ring
    have hu4 : u ≤ 4 * Real.logb 2 m := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hm4
      rwa [Real.logb_pow] at this
    calc Real.logb 2 u ≤ Real.logb 2 (4 * Real.logb 2 m) :=
          Real.logb_le_logb_of_le (by norm_num) hu0 hu4
      _ = Real.logb 2 4 + Real.logb 2 (Real.logb 2 m) :=
          Real.logb_mul (by norm_num) (by linarith : (0 : ℝ) < Real.logb 2 m).ne'
      _ = Real.logb 2 (Real.logb 2 m) + 2 := by
          have : Real.logb 2 (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            norm_num
          rw [this]; ring
  have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  rw [hcast] at h4
  linarith

end M4bT3poly
