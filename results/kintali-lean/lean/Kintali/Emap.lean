import Kintali.SecInd

/-!
# Lemma 2.1: the operators `E_{j,S}`, boxes of residues, degree bounds

`Eop j S P = ∑_{ρ ∈ box j} Y^ρ (∂^S P_ρ)(Y^{2^j})` applies `∂^S` to each `j`-section and
reassembles; `sec_Eop` says its `j`-sections are the `∂^S P_ρ`.
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {I J O σ : Type} [DecidableEq σ] [Fintype σ]

local notation "RYp" => MvPolynomial σ (Free I J O → Bit)

/-- Residues with all entries below `2^j`. -/
def box (j : ℕ) : Finset (σ →₀ ℕ) :=
  univ.image (fun g : σ → Fin (2 ^ j) => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))

theorem mem_box {j : ℕ} {ρ : σ →₀ ℕ} : ρ ∈ box j ↔ ∀ i, ρ i < 2 ^ j := by
  constructor
  · intro h i
    obtain ⟨g, _, rfl⟩ := mem_image.mp h
    simp
  · intro h
    refine mem_image.mpr ⟨fun i => ⟨ρ i, h i⟩, mem_univ _, ?_⟩
    ext i; simp

theorem monomial_one_support_lt {N : ℕ} {ρ : σ →₀ ℕ} (hρ : ∀ i, ρ i < N) :
    ∀ f ∈ (monomial ρ (1 : Free I J O → Bit)).support, ∀ i, f i < N := by
  intro f hf i
  have := support_monomial_subset hf
  rw [mem_singleton] at this
  rw [this]; exact hρ i

/-- `E_{j,S}`. -/
def Eop (j : ℕ) (S : Finset σ) (P : RYp) : RYp :=
  ∑ ρ ∈ box j, monomial ρ (1 : Free I J O → Bit) * expand (2 ^ j) (dT S (sec j ρ P))

/-- The `j`-sections of `E_{j,S} P` are the `∂^S P_ρ`. -/
theorem sec_Eop [Nonempty (Free I J O)] (j : ℕ) (S : Finset σ) (P : RYp) {ρ₀ : σ →₀ ℕ}
    (hρ₀ : ρ₀ ∈ box j) : sec j ρ₀ (Eop j S P) = dT S (sec j ρ₀ P) := by
  classical
  refine sec_ext fun e => ?_
  rw [coeff_sec, Eop, coeff_sum]
  have hρ₀' := mem_box.mp hρ₀
  rw [sum_eq_single ρ₀]
  · rw [mul_comm, coeff_expand_mul (Nat.two_pow_pos j) _ _
      (monomial_one_support_lt hρ₀') e ρ₀ hρ₀', mv_coeff_monomial, if_pos rfl, mul_one]
  · intro ρ hρ hne
    rw [mul_comm, coeff_expand_mul (Nat.two_pow_pos j) _ _
      (monomial_one_support_lt (mem_box.mp hρ)) e ρ₀ hρ₀', mv_coeff_monomial, if_neg (Ne.symm hne),
      mul_zero]
  · intro h; exact absurd hρ₀ h

/-- Decomposing a residue below `2^{j+1}`. -/
theorem box_succ_decomp {j : ℕ} {ρ : σ →₀ ℕ} (hρ : ρ ∈ box (j + 1)) :
    ∃ ρ₀ ∈ box j, ∃ Os : Finset σ, ρ = ρ₀ + 2 ^ j • ind Os := by
  classical
  have h := mem_box.mp hρ
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => ρ i % 2 ^ j),
    mem_box.mpr fun i => by simpa using Nat.mod_lt _ (Nat.two_pow_pos j),
    univ.filter (fun i => 2 ^ j ≤ ρ i), ?_⟩
  ext i
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_equivFunOnFinite_symm, ind_apply, mem_filter, mem_univ, true_and]
  have hi := h i
  rw [pow_succ] at hi
  split_ifs with hge
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ## Degree bounds -/

/-- All exponents of `P` are below `M` in every variable. -/
def DegLt (M : ℕ) (P : RYp) : Prop := ∀ m : σ →₀ ℕ, (∃ i, M ≤ m i) → P.coeff m = 0

theorem DegLt.sec {M j : ℕ} {P : RYp} (h : DegLt (2 ^ j * M) P) (ρ : σ →₀ ℕ) :
    DegLt M (sec j ρ P) := by
  rintro e ⟨i, hi⟩
  rw [coeff_sec]
  refine h _ ⟨i, ?_⟩
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := Nat.mul_le_mul_left (2 ^ j) hi
  omega

theorem DegLt.dT {M : ℕ} {P : RYp} (h : DegLt M P) (S : Finset σ) : DegLt M (dT S P) := by
  rintro f ⟨i, hi⟩
  rw [coeff_dT, h _ ⟨i, by simp only [Finsupp.coe_add, Pi.add_apply]; omega⟩, smul_zero]

theorem DegLt.Eop [Nonempty (Free I J O)] {M j : ℕ} {P : RYp} (h : DegLt (2 ^ j * M) P)
    (S : Finset σ) : DegLt (2 ^ j * M) (Eop j S P) := by
  classical
  rintro m ⟨i, hi⟩
  obtain ⟨m', ν, hm, hν, hm'⟩ : ∃ m' ν : σ →₀ ℕ, m = 2 ^ j • m' + ν ∧
      (∀ k, ν k < 2 ^ j) ∧ m' i = m i / 2 ^ j := by
    refine ⟨Finsupp.equivFunOnFinite.symm (fun k => m k / 2 ^ j),
      Finsupp.equivFunOnFinite.symm (fun k => m k % 2 ^ j), ?_, fun k => ?_, ?_⟩
    · ext k; simp [Nat.div_add_mod]
    · simpa using Nat.mod_lt _ (Nat.two_pow_pos j)
    · simp
  rw [hm]
  unfold Kintali.Eop
  rw [coeff_sum]
  refine sum_eq_zero fun ρ hρ => ?_
  rw [mul_comm, coeff_expand_mul (Nat.two_pow_pos j) _ _
    (monomial_one_support_lt (mem_box.mp hρ)) m' ν hν]
  have : DegLt M (Kintali.dT S (Kintali.sec j ρ P)) := (h.sec ρ).dT S
  rw [this m' ⟨i, ?_⟩, zero_mul]
  rw [hm']
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by rw [mul_comm]; exact hi)

theorem DegLt.mul {M : ℕ} {P Q : RYp} (hP : DegLt M P) (hQ : DegLt M Q) :
    DegLt (2 * M) (P * Q) := by
  classical
  rintro m ⟨i, hi⟩
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [mem_antidiagonal] at hx
  have : M ≤ x.1 i ∨ M ≤ x.2 i := by
    have := congrArg (fun f => f i) hx
    simp only [Finsupp.coe_add, Pi.add_apply] at this
    omega
  rcases this with h | h
  · rw [hP _ ⟨i, h⟩, zero_mul]
  · rw [hQ _ ⟨i, h⟩, mul_zero]

end Kintali
