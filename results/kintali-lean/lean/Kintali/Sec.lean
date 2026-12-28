import Kintali.ExtStep
import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Lemma 2.1: sections

`sec j ρ P` is the `j`-section `P_ρ` of `P = ∑_ρ Y^ρ P_ρ(Y^{2^j})`, characterized by
`coeff e (sec j ρ P) = coeff (2^j e + ρ) P` (`coeff_sec`).
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {I J O σ : Type} [DecidableEq σ]

local notation "RYp" => MvPolynomial σ (Free I J O → Bit)

open Classical in
/-- The `j`-section with residue `ρ`. -/
def sec (j : ℕ) (ρ : σ →₀ ℕ) (P : RYp) : RYp :=
  ∑ m ∈ P.support, if (∀ i, ρ i ≤ m i ∧ 2 ^ j ∣ (m i - ρ i)) then
    monomial (Finsupp.mapRange (fun k => k / 2 ^ j) (by simp) (m - ρ)) (P.coeff m) else 0

theorem coeff_sec (j : ℕ) (ρ : σ →₀ ℕ) (P : RYp) (e : σ →₀ ℕ) :
    (sec j ρ P).coeff e = P.coeff (2 ^ j • e + ρ) := by
  classical
  unfold sec
  rw [coeff_sum]
  have key : ∀ m : σ →₀ ℕ, (∀ i, ρ i ≤ m i ∧ 2 ^ j ∣ (m i - ρ i)) →
      (Finsupp.mapRange (fun k => k / 2 ^ j) (by simp) (m - ρ) = e ↔ m = 2 ^ j • e + ρ) := by
    intro m hm
    constructor
    · intro h
      ext i
      have := congrArg (fun f => f i) h
      simp only [Finsupp.mapRange_apply, Finsupp.coe_tsub, Pi.sub_apply] at this
      obtain ⟨h1, k, hk⟩ := hm i
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hk, Nat.mul_div_cancel_left _ (by positivity)] at this
      subst this
      omega
    · rintro rfl
      ext i
      simp only [Finsupp.mapRange_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_tsub_cancel_right]
      exact Nat.mul_div_cancel_left _ (by positivity)
  by_cases hmem : 2 ^ j • e + ρ ∈ P.support
  · rw [sum_eq_single (2 ^ j • e + ρ)]
    · have hc : ∀ i, ρ i ≤ (2 ^ j • e + ρ) i ∧ 2 ^ j ∣ ((2 ^ j • e + ρ) i - ρ i) := by
        intro i
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_tsub_cancel_right]
        exact ⟨by omega, dvd_mul_right _ _⟩
      rw [if_pos hc, mv_coeff_monomial, if_pos ((key _ hc).mpr rfl).symm]
    · intro m _ hne
      split_ifs with hc
      · rw [mv_coeff_monomial, if_neg (fun h => hne ((key m hc).mp h.symm))]
      · simp
    · intro h; exact absurd hmem h
  · rw [notMem_support_iff.mp hmem]
    refine sum_eq_zero fun m hm => ?_
    split_ifs with hc
    · rw [mv_coeff_monomial, if_neg]
      intro h
      rw [(key m hc).mp h.symm] at hm
      exact hmem hm
    · simp

theorem sec_ext {P Q : RYp} (h : ∀ m, P.coeff m = Q.coeff m) : P = Q := MvPolynomial.ext _ _ h

/-- `0`-sections are the polynomial itself. -/
theorem sec_zero (P : RYp) : sec 0 0 P = P := sec_ext fun e => by
  rw [coeff_sec]; simp

/-- A `(j+1)`-section is a `1`-section of a `j`-section. -/
theorem sec_succ (j : ℕ) (ρ ε : σ →₀ ℕ) (P : RYp) :
    sec (j + 1) (ρ + 2 ^ j • ε) P = sec 1 ε (sec j ρ P) := sec_ext fun e => by
  rw [coeff_sec, coeff_sec, coeff_sec]
  congr 1
  ext i
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sec_add (j : ℕ) (ρ : σ →₀ ℕ) (P Q : RYp) : sec j ρ (P + Q) = sec j ρ P + sec j ρ Q :=
  sec_ext fun e => by simp only [coeff_sec, MvPolynomial.coeff_add]

/-- The indicator exponent `∑_{i ∈ S} e_i`. -/
def ind (S : Finset σ) : σ →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

theorem ind_apply (S : Finset σ) (k : σ) : ind S k = if k ∈ S then 1 else 0 := by
  classical
  simp [ind, Finsupp.single_apply]

theorem ind_insert {S : Finset σ} {i : σ} (hi : i ∉ S) :
    ind (insert i S) = Finsupp.single i 1 + ind S := by
  unfold ind; rw [sum_insert hi]

theorem ind_union {A B : Finset σ} (h : Disjoint A B) : ind (A ∪ B) = ind A + ind B := by
  unfold ind; rw [sum_union h]

/-- Coefficients of `∂^S u`. -/
theorem coeff_dT (S : Finset σ) (u : RYp) (f : σ →₀ ℕ) :
    (dT S u).coeff f = (∏ i ∈ S, (((f i + 1 : ℕ) : Bit))) • u.coeff (f + ind S) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [dT_empty, ind]
  | insert i S hi ih =>
    have hS : ∏ k ∈ S, ((((f + Finsupp.single i 1 : σ →₀ ℕ) k + 1 : ℕ) : Bit)) =
        ∏ k ∈ S, (((f k + 1 : ℕ) : Bit)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have : k ≠ i := fun h => hi (h ▸ hk)
      simp [Finsupp.single_apply, Ne.symm this]
    rw [dT_insert hi, coeff_pderiv, mul_cast_succ, ih, smul_smul, hS,
      Finset.prod_insert hi, ind_insert hi, add_assoc]

/-- **One-sections via derivatives**: `u_ε(Y²) = ∑_{A ⊆ Z} Y^A ∂^{A ∪ O} u`, where `ε = 1_O`
and `Z` is the complement of `O` (the paper: "the odd part … is obtained by `∂_i`, and the
even part by `1 + Y_i ∂_i`"). -/
theorem expand_sec_one [Fintype σ] (Os : Finset σ) (u : RYp) :
    expand 2 (sec 1 (ind Os) u) = ∑ A ∈ (univ \ Os).powerset,
      monomial (ind A) (1 : Free I J O → Bit) * dT (A ∪ Os) u := by
  classical
  refine sec_ext fun n => ?_
  rw [coeff_sum]
  -- each term
  have hterm : ∀ A ∈ (univ \ Os).powerset,
      (monomial (ind A) (1 : Free I J O → Bit) * dT (A ∪ Os) u).coeff n =
        ((∏ i ∈ A, ((n i : ℕ) : Bit)) * ∏ i ∈ Os, ((n i + 1 : ℕ) : Bit)) •
          u.coeff (n + ind Os) := by
    intro A hA
    have hdis : Disjoint A Os := by
      have := mem_powerset.mp hA
      exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (this hx)).2 hx'
    rw [coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul, coeff_dT, prod_union hdis, ind_union hdis]
      have hA1 : ∀ i ∈ A, 1 ≤ n i := fun i hi => by
        have := hle i; rw [ind_apply, if_pos hi] at this; exact this
      congr 1
      · congr 1
        · refine prod_congr rfl fun i hi => ?_
          rw [Finsupp.coe_tsub, Pi.sub_apply, ind_apply, if_pos hi]
          have := hA1 i hi
          congr 1; omega
        · refine prod_congr rfl fun i hi => ?_
          rw [Finsupp.coe_tsub, Pi.sub_apply, ind_apply,
            if_neg (fun h => disjoint_left.mp hdis h hi), Nat.sub_zero]
      · congr 1
        rw [← add_assoc, tsub_add_cancel_of_le hle]
    · obtain ⟨i, hi⟩ : ∃ i, n i < ind A i := by
        by_contra hc; push Not at hc; exact hle (fun i => hc i)
      rw [ind_apply] at hi
      split_ifs at hi with hiA
      · have h0 : n i = 0 := by omega
        rw [prod_eq_zero hiA (by rw [h0]; rfl), zero_mul, zero_smul]
      · omega
  rw [sum_congr rfl hterm, ← sum_smul, ← sum_mul, ← prod_add_one]
  -- combine the two products
  have hprod : (∏ i ∈ univ \ Os, (((n i : ℕ) : Bit) + 1)) * ∏ i ∈ Os, ((n i + 1 : ℕ) : Bit) =
      ∏ i, (((n i : ℕ) : Bit) + 1) := by
    rw [← prod_sdiff (subset_univ Os)]
    push_cast; rfl
  rw [hprod]
  by_cases hev : ∀ i, 2 ∣ n i
  · obtain ⟨e, rfl⟩ : ∃ e : σ →₀ ℕ, n = 2 • e := by
      refine ⟨Finsupp.mapRange (fun k => k / 2) (by simp) n, ?_⟩
      ext i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
      exact (Nat.mul_div_cancel' (hev i)).symm
    rw [coeff_expand_smul _ (by norm_num), coeff_sec, pow_one]
    have : ∀ i, (((2 • e) i : ℕ) : Bit) + 1 = 1 := by
      intro i
      have h2 : (((2 • e) i : ℕ) : Bit) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact hev i
      rw [h2, zero_add]
    rw [prod_congr rfl fun i _ => this i, prod_const_one, one_smul]
  · push Not at hev
    obtain ⟨i, hi⟩ := hev
    rw [coeff_expand_of_not_dvd (sec 1 (ind Os) u) hi]
    have h1 : ((n i : ℕ) : Bit) = 1 := by
      rcases bit01 ((n i : ℕ) : Bit) with h | h
      · exact absurd ((ZMod.natCast_eq_zero_iff _ _).mp h) hi
      · exact h
    rw [prod_eq_zero (mem_univ i) (by rw [h1]; decide), zero_smul]

end Kintali
