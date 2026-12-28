import Kintali.Emap

/-!
# Lemma 2.1: the short bilinear map and the section induction

Inputs `x, y` are indexed by `Jb = σ → Fin (2^b)` (coefficient arrays of the polynomials
`X₀, Y₀` in `q = |σ|` variables with individual degrees below `2^b`).  The outputs are the
coefficients of `Y₀ · E_{0,S₀} ⋯ E_{b-1,S_{b-1}} X₀` for all `S_j` with `|S_j| ≤ h₀`.
`short_exposing` proves that this map is `γ`-exposing with
`γ - 1 = dlev b ≤ (2^{b+1})^{128 r b} - 1` where `|σ| ≤ 2^r`.
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- Coefficient indices. -/
abbrev Jb (σ : Type) (b : ℕ) := σ → Fin (2 ^ b)

/-- The exponent of an index. -/
def toE {b : ℕ} (a : σ → Fin b) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ))

theorem toE_apply {b : ℕ} (a : σ → Fin b) (i : σ) : toE a i = a i := rfl

theorem toE_injective {b : ℕ} : Function.Injective (toE (σ := σ) (b := b)) := by
  intro a a' h
  funext i
  exact Fin.ext (congrArg (fun f => f i) h)

theorem toE_surj {b : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < b) : ∃ a : σ → Fin b, toE a = m :=
  ⟨fun i => ⟨m i, hm i⟩, by ext i; rfl⟩

/-- Outputs: a tuple of derivative sets and a monomial. -/
abbrev Ob (σ : Type) (b h₀ : ℕ) := (Fin b → {S : Finset σ // S.card ≤ h₀}) × (σ → Fin (2 ^ (b + 1)))

variable (b h₀ : ℕ)

local notation "FS" => Free (Jb σ b) (Jb σ b) (Ob σ b h₀)
local notation "RYp" => MvPolynomial σ (FS → Bit)

/-- `X₀ = ∑_a x_a Y^a`. -/
def X0 : RYp := ∑ a : Jb σ b, monomial (toE a) (fun ω : FS => ω.1 a)
/-- `Y₀ = ∑_a y_a Y^a`. -/
def Y0 : RYp := ∑ a : Jb σ b, monomial (toE a) (fun ω : FS => ω.2.1 a)

/-- `Paux Ss k = E_{b-k, S_{b-k}} ⋯ E_{b-1, S_{b-1}} X₀`. -/
def Paux (Ss : ℕ → Finset σ) : ℕ → RYp
  | 0 => X0 b h₀
  | k + 1 => Eop (b - (k + 1)) (Ss (b - (k + 1))) (Paux Ss k)

/-- The polynomial at level `j`: `E_{j,S_j} ⋯ E_{b-1,S_{b-1}} X₀`. -/
def Pl (Ss : ℕ → Finset σ) (j : ℕ) : RYp := Paux b h₀ Ss (b - j)

/-- The derivative sets of an output, extended by `∅`. -/
def SsOf (t : Fin b → {S : Finset σ // S.card ≤ h₀}) : ℕ → Finset σ :=
  fun l => if h : l < b then (t ⟨l, h⟩).1 else ∅

/-- **The short bilinear map.** -/
def Bmap (x y : Jb σ b → Bit) (o : Ob σ b h₀) : Bit :=
  (Y0 b h₀ * Pl b h₀ (SsOf b h₀ o.1) 0).coeff (toE o.2) (x, y, 0)

variable {b h₀}

theorem coeff_X0_toE (a : Jb σ b) :
    (X0 b h₀).coeff (toE a) = fun ω : FS => ω.1 a := by
  classical
  rw [X0, coeff_sum, sum_eq_single a]
  · rw [mv_coeff_monomial, if_pos rfl]
  · intro a' _ hne; rw [mv_coeff_monomial, if_neg (fun h => hne (toE_injective h).symm)]
  · intro h; exact absurd (mem_univ a) h

theorem coeff_Y0_toE (a : Jb σ b) :
    (Y0 b h₀).coeff (toE a) = fun ω : FS => ω.2.1 a := by
  classical
  rw [Y0, coeff_sum, sum_eq_single a]
  · rw [mv_coeff_monomial, if_pos rfl]
  · intro a' _ hne; rw [mv_coeff_monomial, if_neg (fun h => hne (toE_injective h).symm)]
  · intro h; exact absurd (mem_univ a) h

theorem coeff_X0_of_not (m : σ →₀ ℕ) (hm : ∀ a : Jb σ b, toE a ≠ m) :
    (X0 b h₀).coeff m = 0 := by
  classical
  rw [X0, coeff_sum]
  exact sum_eq_zero fun a _ => by rw [mv_coeff_monomial, if_neg (fun h => hm a h.symm)]

theorem coeff_Y0_of_not (m : σ →₀ ℕ) (hm : ∀ a : Jb σ b, toE a ≠ m) :
    (Y0 b h₀).coeff m = 0 := by
  classical
  rw [Y0, coeff_sum]
  exact sum_eq_zero fun a _ => by rw [mv_coeff_monomial, if_neg (fun h => hm a h.symm)]

theorem degLt_X0 : DegLt (2 ^ b) (X0 b h₀ : RYp) := by
  rintro m ⟨i, hi⟩
  refine coeff_X0_of_not m fun a h => ?_
  have := (a i).2
  rw [← h, toE_apply] at hi
  omega

theorem degLt_Y0 : DegLt (2 ^ b) (Y0 b h₀ : RYp) := by
  rintro m ⟨i, hi⟩
  refine coeff_Y0_of_not m fun a h => ?_
  have := (a i).2
  rw [← h, toE_apply] at hi
  omega

theorem DegLt.mono_M {M M' : ℕ} {P : RYp} (h : DegLt M P) (hle : M ≤ M') : DegLt M' P :=
  fun m ⟨i, hi⟩ => h m ⟨i, hle.trans hi⟩

theorem degLt_Paux (Ss : ℕ → Finset σ) (k : ℕ) : DegLt (2 ^ b) (Paux b h₀ Ss k) := by
  induction k with
  | zero => exact degLt_X0
  | succ k ih =>
    have e : 2 ^ b = 2 ^ (b - (k + 1)) * 2 ^ (b - (b - (k + 1))) := by
      rw [← pow_add]; congr 1; omega
    have := (ih.mono_M (le_of_eq e)).Eop (S := Ss (b - (k + 1)))
    rw [← e] at this
    exact this

theorem Paux_congr (Ss Ss' : ℕ → Finset σ) (k : ℕ) (hk : k ≤ b)
    (h : ∀ l, b - k ≤ l → l < b → Ss l = Ss' l) : Paux b h₀ Ss k = Paux b h₀ Ss' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Paux]
    rw [ih (by omega) (fun l hl hlb => h l (by omega) hlb), h (b - (k + 1)) le_rfl (by omega)]

theorem Pl_succ (Ss : ℕ → Finset σ) {j : ℕ} (hj : j + 1 ≤ b) :
    Pl b h₀ Ss j = Eop j (Ss j) (Pl b h₀ Ss (j + 1)) := by
  unfold Pl
  have e : b - j = (b - (j + 1)) + 1 := by omega
  rw [e, Paux]
  have e2 : b - (b - (j + 1) + 1) = j := by omega
  rw [e2]

/-! ## Coefficients do not depend on `w` -/

/-- Functions that do not depend on the mask `w`. -/
def WI : Submodule Bit (FS → Bit) where
  carrier := {c | ∀ ω : FS, c ω = c (ω.1, ω.2.1, 0)}
  add_mem' := fun ha hb ω => by simp only [Pi.add_apply]; rw [ha ω, hb ω]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c x hx ω => by simp only [Pi.smul_apply]; rw [hx ω]

theorem WI.mul {c c' : FS → Bit} (h : c ∈ (WI : Submodule Bit (FS → Bit)))
    (h' : c' ∈ (WI : Submodule Bit (FS → Bit))) : c * c' ∈ (WI : Submodule Bit (FS → Bit)) :=
  fun ω => by simp only [Pi.mul_apply]; rw [h ω, h' ω]

theorem WI.one : (1 : FS → Bit) ∈ (WI : Submodule Bit (FS → Bit)) := fun _ => rfl

theorem cw_WI_X0 : CW (WI : Submodule Bit (FS → Bit)) (X0 b h₀) :=
  CW.sum _ _ fun a _ => CW.monomial (by exact fun _ => rfl) _

theorem cw_WI_Y0 : CW (WI : Submodule Bit (FS → Bit)) (Y0 b h₀) :=
  CW.sum _ _ fun a _ => CW.monomial (by exact fun _ => rfl) _

theorem CW.sec' {M : Submodule Bit (FS → Bit)} {P : RYp} (h : CW M P) (j : ℕ) (ρ : σ →₀ ℕ) :
    CW M (sec j ρ P) := fun e => by rw [coeff_sec]; exact h _

theorem CW.dT' {M : Submodule Bit (FS → Bit)} {P : RYp} (h : CW M P) (S : Finset σ) :
    CW M (dT S P) := fun e => by rw [coeff_dT]; exact M.smul_mem _ (h _)

theorem CW.expand' {M : Submodule Bit (FS → Bit)} {P : RYp} (h : CW M P) (N : ℕ) :
    CW M (expand N P) := by
  rw [P.as_sum, map_sum]
  refine CW.sum _ _ fun e _ => ?_
  rw [expand_monomial]
  exact CW.monomial (h e) _

theorem CW.monomial_one_mul' {P : RYp} (h : CW (WI : Submodule Bit (FS → Bit)) P)
    (ρ : σ →₀ ℕ) : CW (WI : Submodule Bit (FS → Bit)) (MvPolynomial.monomial ρ 1 * P) :=
  CW.mul (fun _ ha _ hb => WI.mul ha hb) (CW.monomial WI.one ρ) h

theorem cw_WI_Paux (Ss : ℕ → Finset σ) (k : ℕ) :
    CW (WI : Submodule Bit (FS → Bit)) (Paux b h₀ Ss k) := by
  induction k with
  | zero => exact cw_WI_X0
  | succ k ih =>
    simp only [Paux, Eop]
    exact CW.sum _ _ fun ρ _ => CW.monomial_one_mul' ((((ih.sec' _ ρ).dT' _).expand' _)) ρ

/-! ## The base of the induction: the outputs are good at zero -/

theorem base_good (Ss : ℕ → Finset σ) (hSs : ∀ l, (Ss l).card ≤ h₀) :
    GoodP (Bmap b h₀) 0 (Y0 b h₀ * Pl b h₀ Ss 0) := by
  intro m
  by_cases hm : ∀ i, m i < 2 ^ (b + 1)
  · obtain ⟨m'', rfl⟩ := toE_surj hm
    let t : Fin b → {S : Finset σ // S.card ≤ h₀} := fun l => ⟨Ss l, hSs l⟩
    have hP : Pl b h₀ (SsOf b h₀ t) 0 = Pl b h₀ Ss 0 := by
      unfold Pl
      refine Paux_congr _ _ _ (by omega) fun l _ hl => ?_
      simp [SsOf, hl, t]
    have hc : (Y0 b h₀ * Pl b h₀ Ss 0).coeff (toE m'') =
        fun ω : FS => Bmap b h₀ ω.1 ω.2.1 (t, m'') := by
      funext ω
      have hw := CW.mul (fun _ ha _ hb => WI.mul ha hb) cw_WI_Y0 (cw_WI_Paux Ss (b - 0))
        (toE m'') ω
      unfold Bmap
      rw [hP]
      exact hw
    rw [hc]
    exact good_output _ _
  · push Not at hm
    have hdeg := (degLt_Y0 (b := b) (h₀ := h₀)).mul (degLt_Paux Ss (b - 0))
    rw [← pow_succ'] at hdeg
    have : (Y0 b h₀ * Pl b h₀ Ss 0).coeff m = 0 := hdeg m hm
    rw [this]
    exact Good.zero

/-! ## The section induction -/

/-- The goodness parameter at level `j`. -/
def dlev (b r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => dIter (2 ^ b) (dlev b r j) (128 * r)

theorem dlev_bound (b r j : ℕ) : dlev b r j + 1 ≤ (2 * 2 ^ b) ^ (128 * r * j) := by
  induction j with
  | zero => simp [dlev]
  | succ j ih =>
    simp only [dlev]
    have := dIter_bound (2 ^ b) (dlev b r j) (Nat.one_le_two_pow) (128 * r)
    calc dIter (2 ^ b) (dlev b r j) (128 * r) + 1
        ≤ (2 * 2 ^ b) ^ (128 * r) * (dlev b r j + 1) := this
      _ ≤ (2 * 2 ^ b) ^ (128 * r) * (2 * 2 ^ b) ^ (128 * r * j) := Nat.mul_le_mul_left _ ih
      _ = (2 * 2 ^ b) ^ (128 * r * (j + 1)) := by rw [← pow_add]; ring_nf

theorem cw_lin_Y0 :
    CW (Vis (Bmap b h₀) ⊓ Low (Jb σ b) (Jb σ b) (Ob σ b h₀) 1) (Y0 b h₀) :=
  CW.sum _ _ fun a _ => CW.monomial (Submodule.mem_inf.mpr ⟨Vis.y_mem _ a, Low.y_mem a⟩) _

theorem section_induction (r : ℕ) (hb : 1 ≤ b) (hh₀ : 64 * (b + 1) ≤ h₀)
    (hr : Fintype.card σ ≤ 2 ^ r) :
    ∀ j ≤ b, ∀ Ss : ℕ → Finset σ, (∀ l, (Ss l).card ≤ h₀) →
      ∀ ρ ∈ box j, ∀ ρ' ∈ box j,
        GoodP (Bmap b h₀) (dlev b r j) (sec j ρ (Y0 b h₀) * sec j ρ' (Pl b h₀ Ss j)) := by
  haveI : Nonempty FS := ⟨((fun _ => 0), (fun _ => 0), (fun _ => 0))⟩
  intro j
  induction j with
  | zero =>
    intro _ Ss hSs ρ hρ ρ' hρ'
    have h0 : ∀ ρ ∈ (box 0 : Finset (σ →₀ ℕ)), ρ = 0 := fun ρ hρ => by
      ext i; have := mem_box.mp hρ i; simp at this; simp [this]
    rw [h0 ρ hρ, h0 ρ' hρ', sec_zero, sec_zero]
    exact base_good Ss hSs
  | succ j ih =>
    intro hj Ss hSs ρ hρ ρ' hρ'
    obtain ⟨ρ₀, hρ₀, Os, rfl⟩ := box_succ_decomp hρ
    obtain ⟨ρ₀', hρ₀', Os', rfl⟩ := box_succ_decomp hρ'
    rw [sec_succ, sec_succ]
    refine good_sec_succ _ _ (fun T => ?_) Os Os'
    -- the family of `j`-sections of `Y₀`
    let 𝒰 : Set RYp := {u | ∃ ρ ∈ box j, u = sec j ρ (Y0 b h₀)}
    have hUlin : ∀ u ∈ 𝒰, LinP (Bmap b h₀) u := by
      rintro u ⟨ρ, _, rfl⟩; exact cw_lin_Y0.sec' j ρ
    have hUdeg : ∀ u ∈ 𝒰, ∀ f ∈ u.support, ∀ i, f i < 2 ^ b := by
      rintro u ⟨ρ, _, rfl⟩ f hf i
      have hd : DegLt (2 ^ b) (sec j ρ (Y0 b h₀) : RYp) :=
        (degLt_Y0.mono_M (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j))).sec ρ
      by_contra hc
      push Not at hc
      exact (MvPolynomial.mem_support_iff.mp hf) (hd f ⟨i, hc⟩)
    have hUcov : ∀ a : Jb σ b, ∃ u ∈ 𝒰, ∃ ν : σ →₀ ℕ, u.coeff ν = fun ω : FS => ω.2.1 a := by
      intro a
      refine ⟨sec j (Finsupp.equivFunOnFinite.symm fun i => toE a i % 2 ^ j) (Y0 b h₀),
        ⟨_, mem_box.mpr fun i => by simpa using Nat.mod_lt _ (Nat.two_pow_pos j), rfl⟩,
        Finsupp.equivFunOnFinite.symm fun i => toE a i / 2 ^ j, ?_⟩
      rw [coeff_sec]
      have : 2 ^ j • (Finsupp.equivFunOnFinite.symm fun i => toE a i / 2 ^ j) +
          (Finsupp.equivFunOnFinite.symm fun i => toE a i % 2 ^ j) = toE a := by
        ext i; simp [Nat.div_add_mod]
      rw [this, coeff_Y0_toE]
    have hgood : ∀ u' ∈ 𝒰, ∀ T' : Finset σ, T'.card ≤ h₀ →
        GoodP (Bmap b h₀) (dlev b r j)
          (u' * dT T' (sec j ρ₀' (Pl b h₀ Ss (j + 1)))) := by
      rintro u' ⟨ρ₁, hρ₁, rfl⟩ T' hT'
      let Ss' := Function.update Ss j T'
      have hSs' : ∀ l, (Ss' l).card ≤ h₀ := by
        intro l; by_cases hl : l = j
        · subst hl; simp [Ss', hT']
        · simp [Ss', hl, hSs l]
      have hP' : Pl b h₀ Ss' (j + 1) = Pl b h₀ Ss (j + 1) := by
        unfold Pl
        refine Paux_congr _ _ _ (by omega) fun l hl _ => ?_
        have : l ≠ j := by omega
        simp [Ss', this]
      have := ih (by omega) Ss' hSs' ρ₁ hρ₁ ρ₀' hρ₀'
      rw [Pl_succ Ss' hj, sec_Eop _ _ _ hρ₀', hP'] at this
      simpa [Ss'] using this
    refine ext_iter (Bmap b h₀) (dlev b r j) h₀ b hb hh₀ 𝒰 hUlin hUdeg hUcov
      (sec j ρ₀' (Pl b h₀ Ss (j + 1))) hgood (128 * r) _ ⟨ρ₀, hρ₀, rfl⟩ T ?_
    calc T.card ≤ Fintype.card σ := card_le_univ T
      _ ≤ 2 ^ r := hr
      _ ≤ 2 ^ r * h₀ := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ grow^[128 * r] h₀ := grow_reach (by omega) r

/-- **Lemma 2.1 for fixed parameters**: the map `Bmap b h₀` is `(dlev b r b + 1)`-exposing. -/
theorem short_exposing (r : ℕ) (hb : 1 ≤ b) (hh₀ : 64 * (b + 1) ≤ h₀)
    (hr : Fintype.card σ ≤ 2 ^ r) :
    Exposing (Bmap (σ := σ) b h₀) (dlev b r b + 1) := by
  refine exposing_of_good fun i j => ?_
  have h := section_induction (σ := σ) (b := b) (h₀ := h₀) r hb hh₀ hr b le_rfl
    (fun _ => ∅) (fun _ => by simp) (toE j) (mem_box.mpr fun k => (j k).2)
    (toE i) (mem_box.mpr fun k => (i k).2) 0
  have hPl : Pl b h₀ (fun _ => (∅ : Finset σ)) b = X0 b h₀ := by
    unfold Pl; rw [Nat.sub_self]; rfl
  rw [hPl] at h
  have e : (sec b (toE j) (Y0 b h₀) * sec b (toE i) (X0 b h₀)).coeff 0 =
      fun ω : FS => ω.1 i * ω.2.1 j := by
    classical
    rw [coeff_mul, Finsupp.antidiagonal_zero, sum_singleton, coeff_sec,
      coeff_sec, smul_zero, zero_add, zero_add, coeff_Y0_toE, coeff_X0_toE]
    funext ω; simp [mul_comm]
  rwa [e] at h

end Kintali
