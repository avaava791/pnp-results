import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer

/-!
# Polynomial upper bounds for the inverter size formula

Bound `windowedInverterBinaryBound n w` (the size formula of CSLib Frontier's inverter built from
Batcher networks, `O(n log² n)`) from above by a crude quadratic. With `p = Nat.clog 2 n` and
`P = 2 ^ p` we use `P ≤ 2 n` (for `n ≥ 1`) and `p ^ 2 ≤ 2 P`.

* `M4bT3poly.W_le`: `windowedInverterBinaryBound n 1 ≤ 26 n² + 12 n + 6`.
* `M4bT3poly.inv_le`: the inverter size
  `windowedInverterBinaryBound n (n + 1) + Nat.clog 2 (n + 1) + 2 ≤ 27 n² + 16 n + 8`.
-/

open Cslib.Circuits.Boolean.MarkovFischer

namespace M4bT3poly

theorem sq_le_two_pow_succ (p : ℕ) : p ^ 2 ≤ 2 ^ (p + 1) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    have h1 : p < 2 ^ p := Nat.lt_two_pow_self
    have h2 : 2 ^ (p + 1 + 1) = 2 * 2 ^ (p + 1) := by ring
    have h3 : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
    rw [h2]
    nlinarith

/-- Bound for the part of the inverter formula that does not depend on the window width. -/
theorem core_part_le (n : ℕ) :
    (5 * 2 ^ Nat.clog 2 n * (Nat.clog 2 n) ^ 2 + 3 * 2 ^ Nat.clog 2 n * Nat.clog 2 n) / 2 +
      6 * 2 ^ Nat.clog 2 n ≤ 26 * n ^ 2 + 12 * n + 6 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set p := Nat.clog 2 n
    set P := 2 ^ p with hP
    have hP2 : P ≤ 2 * n := Nat.pow_clog_le_mul (by norm_num) hn.ne'
    have hpP : p ≤ P := Nat.lt_two_pow_self.le
    have hp2 : p ^ 2 ≤ 2 * P :=
      calc p ^ 2 ≤ 2 ^ (p + 1) := sq_le_two_pow_succ p
        _ = 2 * P := by rw [hP]; ring
    have h1 : 5 * P * p ^ 2 + 3 * P * p ≤ 13 * P ^ 2 := by nlinarith
    have h2 : 13 * P ^ 2 ≤ 2 * (26 * n ^ 2) := by nlinarith
    have h3 : (5 * P * p ^ 2 + 3 * P * p) / 2 ≤ 26 * n ^ 2 :=
      Nat.div_le_of_le_mul (h1.trans h2)
    omega

theorem W_le (n : ℕ) : windowedInverterBinaryBound n 1 ≤ 26 * n ^ 2 + 12 * n + 6 := by
  unfold windowedInverterBinaryBound
  simpa using core_part_le n

theorem clog_succ_le (n : ℕ) : Nat.clog 2 (n + 1) ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self

theorem inv_le (n : ℕ) :
    windowedInverterBinaryBound n (n + 1) + Nat.clog 2 (n + 1) + 2 ≤ 27 * n ^ 2 + 16 * n + 8 := by
  unfold windowedInverterBinaryBound
  have h1 := core_part_le n
  have h2 := clog_succ_le n
  have h3 : (n + 1 - 1) * (Nat.clog 2 (n + 1) + 3) ≤ n * (n + 3) := by
    rw [Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left n (by omega)
  nlinarith

end M4bT3poly
