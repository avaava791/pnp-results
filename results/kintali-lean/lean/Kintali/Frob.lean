import Kintali.Coeffwise
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Characteristic two facts used by the determinant step of Lemma 2.1

* `pow_two_pow_eq_expand`: over functions with bit values, `μ^{2^t} = μ(Y^{2^t})`
  (the paper: "`µ(Y)^N = µ(Y_1^N, …, Y_q^N)` pointwise, since its coefficients take values
  in F₂").
* `coeff_comp_X_add_C`: for `deg P ≤ 2N - 1`, `N = 2^t`, the coefficient of `Z^{N-1}` in
  `P(Z + μ)` is `P_{N-1} + μ^N P_{2N-1}` (the paper's binomial parity claim).
-/

noncomputable section
namespace Kintali
open Finset

section Mv
open MvPolynomial

variable {Ω σ : Type}

theorem fun_pow_two_pow (c : Ω → Bit) (t : ℕ) : c ^ (2 ^ t) = c := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_mul, ih]
    funext ω
    simp [sq, bit_mul_self]

theorem pow_two_pow_eq_expand [Nonempty Ω] (μ : MvPolynomial σ (Ω → Bit)) (t : ℕ) :
    μ ^ (2 ^ t) = expand (2 ^ t) μ := by
  have : CharP (Ω → Bit) 2 := inferInstance
  rw [← map_iterateFrobenius_expand 2 μ t]
  have h : iterateFrobenius (Ω → Bit) 2 t = RingHom.id _ :=
    RingHom.ext fun c => by simp [iterateFrobenius_def, fun_pow_two_pow]
  rw [h, map_id]

/-- Coefficient of `expand N μ * w` at `N • m + ν`, when `ν` and all exponents of `w` are
below `N` in every variable. -/
theorem coeff_expand_mul {N : ℕ} (hN : 0 < N) (μ w : MvPolynomial σ (Ω → Bit))
    (hw : ∀ f ∈ w.support, ∀ i, f i < N) (m ν : σ →₀ ℕ) (hν : ∀ i, ν i < N) :
    (expand N μ * w).coeff (N • m + ν) = μ.coeff m * w.coeff ν := by
  classical
  conv_lhs => rw [μ.as_sum]
  rw [map_sum, Finset.sum_mul, coeff_sum]
  simp only [expand_monomial]
  rw [Finset.sum_eq_single m]
  · rw [coeff_monomial_mul', if_pos (le_add_right le_rfl), add_tsub_cancel_left]
  · intro e _ hem
    rw [coeff_monomial_mul']
    split_ifs with hle
    · have hz : w.coeff (N • m + ν - N • e) = 0 := by
        by_contra hne
        have hmem : N • m + ν - N • e ∈ w.support := mem_support_iff.mpr hne
        apply hem
        ext i
        have h1 := hw _ hmem i
        have h2 := hle i
        have h3 := hν i
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
        have h4 : e i ≤ m i := by
          by_contra hc
          push Not at hc
          have := Nat.mul_le_mul_left N hc
          rw [Nat.mul_succ] at this
          omega
        have h5 : m i ≤ e i := by
          by_contra hc
          push Not at hc
          have := Nat.mul_le_mul_left N hc
          rw [Nat.mul_succ] at this
          omega
        omega
      rw [hz, mul_zero]
    · rfl
  · intro hm
    rw [notMem_support_iff.mp hm]
    simp

end Mv

section Binomial
open Polynomial

variable {R : Type} [CommRing R] [CharP R 2]

theorem coeff_X_add_C_pow_lt {N : ℕ} (μ : R) (k : ℕ) (hk : k < N) :
    ((X + C μ) ^ k).coeff (N - 1) = if k = N - 1 then 1 else 0 := by
  rw [coeff_X_add_C_pow]
  split_ifs with h
  · subst h; simp
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h']; simp
    · omega

theorem X_add_C_pow_two_pow (μ : R) (t : ℕ) :
    (X + C μ) ^ (2 ^ t) = X ^ (2 ^ t) + C (μ ^ (2 ^ t)) := by
  rw [add_pow_char_pow, C_pow]

/-- The coefficient of `Z^{N-1}` in `(Z + μ)^k` for `k < 2N`, `N = 2^t`: it is one at
`k = N - 1`, `μ^N` at `k = 2N - 1`, and zero otherwise. -/
theorem coeff_X_add_C_pow_two (μ : R) (t : ℕ) (k : ℕ) (hk : k < 2 * 2 ^ t) :
    ((X + C μ) ^ k).coeff (2 ^ t - 1) =
      (if k = 2 ^ t - 1 then 1 else 0) + (if k = 2 * 2 ^ t - 1 then μ ^ (2 ^ t) else 0) := by
  have hN : 0 < 2 ^ t := Nat.two_pow_pos t
  by_cases hlt : k < 2 ^ t
  · rw [coeff_X_add_C_pow_lt μ k hlt]
    have : k ≠ 2 * 2 ^ t - 1 := by omega
    simp [this]
  · push Not at hlt
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 ^ t + r := ⟨k - 2 ^ t, by omega⟩
    rw [pow_add, X_add_C_pow_two_pow, add_mul, coeff_add, coeff_X_pow_mul']
    have h1 : ¬ (2 ^ t ≤ 2 ^ t - 1) := by omega
    have h2 : 2 ^ t + r ≠ 2 ^ t - 1 := by omega
    rw [if_neg h1, zero_add, coeff_C_mul, coeff_X_add_C_pow_lt μ r (by omega)]
    by_cases hr : r = 2 ^ t - 1
    · have h3 : 2 ^ t + r = 2 * 2 ^ t - 1 := by omega
      rw [if_pos hr, if_neg h2, if_pos h3]
      simp
    · have h3 : 2 ^ t + r ≠ 2 * 2 ^ t - 1 := by omega
      rw [if_neg hr, if_neg h2, if_neg h3]
      simp

/-- `[Z^{N-1}] P(Z + μ) = P_{N-1} + μ^N P_{2N-1}` when `deg P < 2N`, `N = 2^t`. -/
theorem coeff_comp_X_add_C (P : R[X]) (μ : R) (t : ℕ) (hP : P.natDegree < 2 * 2 ^ t) :
    (P.comp (X + C μ)).coeff (2 ^ t - 1) =
      P.coeff (2 ^ t - 1) + μ ^ (2 ^ t) * P.coeff (2 * 2 ^ t - 1) := by
  classical
  rw [comp, eval₂_eq_sum_range' C hP, finsetSum_coeff]
  simp only [coeff_C_mul]
  rw [Finset.sum_congr rfl fun k hk =>
    by rw [coeff_X_add_C_pow_two μ t k (Finset.mem_range.mp hk)]]
  simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range]
  have h1 : 2 ^ t - 1 < 2 * 2 ^ t := by omega
  have h2 : 2 * 2 ^ t - 1 < 2 * 2 ^ t := by have := Nat.two_pow_pos t; omega
  rw [if_pos h1, if_pos h2, mul_comm]

end Binomial

end Kintali
