import Kintali.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Coefficientwise properties of polynomial-valued functions

A function with values in a polynomial ring is modelled as a polynomial whose coefficients
are functions `Ω → Bit`.  "Visible coefficient by coefficient" and "degree at most `d` in `y`
coefficient by coefficient" become `CW M p : ∀ m, coeff m p ∈ M` for a space `M`.
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

/-- `coeff m (monomial n a)`, in one orientation for every Mathlib version. -/
theorem mv_coeff_monomial {σ' R : Type} [CommSemiring R] [DecidableEq σ'] (m n : σ' →₀ ℕ) (a : R) :
    (MvPolynomial.monomial n a : MvPolynomial σ' R).coeff m = if m = n then a else 0 := by
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg h]; simp [MvPolynomial.coeff_monomial, h, Ne.symm h]

variable {Ω σ : Type}

/-- All coefficients of `p` lie in the space `M`. -/
def CW (M : Submodule Bit (Ω → Bit)) (p : MvPolynomial σ (Ω → Bit)) : Prop :=
  ∀ m, p.coeff m ∈ M

/-- `CW M` as a submodule of the polynomial ring. -/
def CWsub (M : Submodule Bit (Ω → Bit)) : Submodule Bit (MvPolynomial σ (Ω → Bit)) where
  carrier := {p | CW M p}
  add_mem' := fun ha hb m => by rw [MvPolynomial.coeff_add]; exact M.add_mem (ha m) (hb m)
  zero_mem' := fun m => by simp
  smul_mem' := fun c p hp m => by simpa using M.smul_mem c (hp m)

theorem CW.add {M : Submodule Bit (Ω → Bit)} {p q : MvPolynomial σ (Ω → Bit)}
    (hp : CW M p) (hq : CW M q) : CW M (p + q) := (CWsub M).add_mem hp hq

theorem CW.sub {M : Submodule Bit (Ω → Bit)} {p q : MvPolynomial σ (Ω → Bit)}
    (hp : CW M p) (hq : CW M q) : CW M (p - q) := (CWsub M).sub_mem hp hq

theorem CW.neg {M : Submodule Bit (Ω → Bit)} {p : MvPolynomial σ (Ω → Bit)}
    (hp : CW M p) : CW M (-p) := (CWsub M).neg_mem hp

theorem CW.zero {M : Submodule Bit (Ω → Bit)} : CW M (0 : MvPolynomial σ (Ω → Bit)) :=
  (CWsub M).zero_mem

theorem CW.sum {M : Submodule Bit (Ω → Bit)} {ι : Type} (s : Finset ι)
    (p : ι → MvPolynomial σ (Ω → Bit)) (h : ∀ i ∈ s, CW M (p i)) : CW M (∑ i ∈ s, p i) :=
  (CWsub M).sum_mem h

theorem CW.mono {M M' : Submodule Bit (Ω → Bit)} (hle : M ≤ M')
    {p : MvPolynomial σ (Ω → Bit)} (hp : CW M p) : CW M' p := fun m => hle (hp m)

theorem CW.C {M : Submodule Bit (Ω → Bit)} {c : Ω → Bit} (hc : c ∈ M) :
    CW M (MvPolynomial.C c : MvPolynomial σ (Ω → Bit)) := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact M.zero_mem

theorem CW.monomial {M : Submodule Bit (Ω → Bit)} {c : Ω → Bit} (hc : c ∈ M) (e : σ →₀ ℕ) :
    CW M (MvPolynomial.monomial e c : MvPolynomial σ (Ω → Bit)) := by
  classical
  intro m
  rw [mv_coeff_monomial]
  split_ifs
  · exact hc
  · exact M.zero_mem

/-- Products: if `M · M' ⊆ M''` on functions then the same holds coefficientwise. -/
theorem CW.mul {M M' M'' : Submodule Bit (Ω → Bit)}
    (h : ∀ a ∈ M, ∀ b ∈ M', a * b ∈ M'') {p q : MvPolynomial σ (Ω → Bit)}
    (hp : CW M p) (hq : CW M' q) : CW M'' (p * q) := by
  classical
  intro m
  rw [coeff_mul]
  exact M''.sum_mem fun x _ => h _ (hp _) _ (hq _)

theorem CW.C_mul {M M' : Submodule Bit (Ω → Bit)} {c : Ω → Bit}
    (h : ∀ b ∈ M, c * b ∈ M') {p : MvPolynomial σ (Ω → Bit)} (hp : CW M p) :
    CW M' (MvPolynomial.C c * p) := by
  intro m
  rw [coeff_C_mul]
  exact h _ (hp m)

/-- A coefficientwise decomposition along `M ⊔ M'`. -/
theorem CW.sup_split {M M' : Submodule Bit (Ω → Bit)} {p : MvPolynomial σ (Ω → Bit)}
    (hp : CW (M ⊔ M') p) : ∃ q r, p = q + r ∧ CW M q ∧ CW M' r := by
  classical
  have h := fun m => Submodule.mem_sup.mp (hp m)
  choose a ha b hb hab using h
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (a m),
    ∑ m ∈ p.support, MvPolynomial.monomial m (b m), ?_, ?_, ?_⟩
  · rw [← sum_add_distrib]
    conv_lhs => rw [p.as_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← map_add, hab]
  · exact CW.sum _ _ fun m _ => CW.monomial (ha m) m
  · exact CW.sum _ _ fun m _ => CW.monomial (hb m) m

/-- Coefficientwise subring: if `M` is a subring then so is `{p | CW M p}`. -/
def CWring (M : Subring (Ω → Bit)) : Subring (MvPolynomial σ (Ω → Bit)) where
  carrier := {p | ∀ m, p.coeff m ∈ M}
  mul_mem' := fun {p q} hp hq m => by
    classical
    rw [coeff_mul]
    exact M.sum_mem fun x _ => M.mul_mem (hp _) (hq _)
  one_mem' := fun m => by
    classical
    rw [coeff_one]; split_ifs
    · exact M.one_mem
    · exact M.zero_mem
  add_mem' := fun {p q} hp hq m => by rw [MvPolynomial.coeff_add]; exact M.add_mem (hp m) (hq m)
  zero_mem' := fun m => by simp
  neg_mem' := fun {p} hp m => by rw [MvPolynomial.coeff_neg]; exact M.neg_mem (hp m)

/-! ## Two layers: polynomials in `Z` over the polynomial ring -/

open Polynomial in
/-- Polynomials in `Z` whose coefficients (in the `Y`-polynomial ring) are coefficientwise in
the subring `M`. -/
def CWZring (M : Subring (Ω → Bit)) : Subring (Polynomial (MvPolynomial σ (Ω → Bit))) where
  carrier := {P | ∀ k, P.coeff k ∈ CWring (σ := σ) M}
  mul_mem' := fun {P Q} hP hQ k => by
    classical
    rw [Polynomial.coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hP _) (hQ _)
  one_mem' := fun k => by
    rw [Polynomial.coeff_one]; split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  add_mem' := fun {P Q} hP hQ k => by
    rw [Polynomial.coeff_add]; exact Subring.add_mem _ (hP k) (hQ k)
  zero_mem' := fun k => by rw [Polynomial.coeff_zero]; exact Subring.zero_mem _
  neg_mem' := fun {P} hP k => by rw [Polynomial.coeff_neg]; exact Subring.neg_mem _ (hP k)

/-- Coefficientwise in a space, two layers. -/
def CWZ (M : Submodule Bit (Ω → Bit)) (P : Polynomial (MvPolynomial σ (Ω → Bit))) : Prop :=
  ∀ k, CW M (P.coeff k)

theorem CWZ.add {M : Submodule Bit (Ω → Bit)} {P Q : Polynomial (MvPolynomial σ (Ω → Bit))}
    (hP : CWZ M P) (hQ : CWZ M Q) : CWZ M (P + Q) := fun k => by
  rw [Polynomial.coeff_add]; exact (hP k).add (hQ k)

theorem CWZ.mul {M M' M'' : Submodule Bit (Ω → Bit)}
    (h : ∀ a ∈ M, ∀ b ∈ M', a * b ∈ M'') {P Q : Polynomial (MvPolynomial σ (Ω → Bit))}
    (hP : CWZ M P) (hQ : CWZ M' Q) : CWZ M'' (P * Q) := fun k => by
  classical
  rw [Polynomial.coeff_mul]
  exact CW.sum _ _ fun x _ => CW.mul h (hP _) (hQ _)

theorem CWZ.C {M : Submodule Bit (Ω → Bit)} {p : MvPolynomial σ (Ω → Bit)} (hp : CW M p) :
    CWZ M (Polynomial.C p) := fun k => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact hp
  · exact CW.zero

theorem CWZ.C_mul_X {M : Submodule Bit (Ω → Bit)} {p : MvPolynomial σ (Ω → Bit)}
    (hp : CW M p) : CWZ M (Polynomial.C p * Polynomial.X) := fun k => by
  rw [Polynomial.coeff_C_mul_X]; split_ifs
  · exact hp
  · exact CW.zero

theorem CWZ.zero {M : Submodule Bit (Ω → Bit)} :
    CWZ M (0 : Polynomial (MvPolynomial σ (Ω → Bit))) := fun k => by
  rw [Polynomial.coeff_zero]; exact CW.zero

theorem CWZ.neg {M : Submodule Bit (Ω → Bit)} {P : Polynomial (MvPolynomial σ (Ω → Bit))}
    (hP : CWZ M P) : CWZ M (-P) := fun k => by
  rw [Polynomial.coeff_neg]; exact (hP k).neg

theorem CWZ.sum {M : Submodule Bit (Ω → Bit)} {ι : Type} (s : Finset ι)
    (P : ι → Polynomial (MvPolynomial σ (Ω → Bit))) (h : ∀ i ∈ s, CWZ M (P i)) :
    CWZ M (∑ i ∈ s, P i) := fun k => by
  rw [Polynomial.finsetSum_coeff]; exact CW.sum _ _ fun i hi => h i hi k

theorem CWZ.zsmul {M : Submodule Bit (Ω → Bit)} {P : Polynomial (MvPolynomial σ (Ω → Bit))}
    (z : ℤ) (hP : CWZ M P) : CWZ M (z • P) := by
  let S : AddSubgroup (Polynomial (MvPolynomial σ (Ω → Bit))) :=
    { carrier := {Q | CWZ M Q}
      add_mem' := fun ha hb => CWZ.add ha hb
      zero_mem' := CWZ.zero
      neg_mem' := fun ha => CWZ.neg ha }
  exact S.zsmul_mem hP z

end Kintali
