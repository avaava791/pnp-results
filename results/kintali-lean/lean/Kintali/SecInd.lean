import Kintali.Sec

/-!
# Lemma 2.1: the section induction step

`good_sec_succ`: if `u ∂^T v` is good at `d` for every `T` (all derivative orders, which
`ext_iter` provides), then every product of a `1`-section of `u` and a `1`-section of `v` is
good at `d` (the paper: "the product-rule identity also gives goodness for products
`(∂^C u)(∂^{C'} v)` … These are the required products of `(j+1)`-sections").
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {I J O σ : Type} [DecidableEq σ] [DecidableEq J]

local notation "RYp" => MvPolynomial σ (Free I J O → Bit)

theorem GoodP.monomial_mul {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {p : RYp}
    (h : GoodP B d p) (s : σ →₀ ℕ) : GoodP B d (monomial s (1 : Free I J O → Bit) * p) := by
  intro m
  rw [coeff_monomial_mul']
  split_ifs
  · rw [one_mul]; exact h _
  · exact Good.zero

theorem GoodP.of_expand {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {p : RYp}
    (h : GoodP B d (expand 2 p)) : GoodP B d p := by
  intro m
  have := h (2 • m)
  rwa [coeff_expand_smul _ (by norm_num)] at this

/-- Products `(∂^C u)(∂^{C'} v)` are good when all `u ∂^T v` are. -/
theorem good_dT_mul_dT {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} (u v : RYp)
    (h : ∀ T : Finset σ, GoodP B d (u * dT T v)) (C C' : Finset σ) :
    GoodP B d (dT C u * dT C' v) := by
  rw [leibniz_dT]
  refine GoodP.sum _ _ fun R _ => ?_
  rw [dT_dT]
  split_ifs
  · exact (h _).dT R
  · rw [mul_zero, map_zero]; exact GoodP.zero

/-- **The section step**: products of `1`-sections are good. -/
theorem good_sec_succ [Fintype σ] {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} (u v : RYp)
    (h : ∀ T : Finset σ, GoodP B d (u * dT T v)) (Os Os' : Finset σ) :
    GoodP B d (sec 1 (ind Os) u * sec 1 (ind Os') v) := by
  refine GoodP.of_expand ?_
  rw [map_mul, expand_sec_one, expand_sec_one, sum_mul_sum]
  refine GoodP.sum _ _ fun A _ => GoodP.sum _ _ fun A' _ => ?_
  have e : monomial (ind A) (1 : Free I J O → Bit) * dT (A ∪ Os) u *
      (monomial (ind A') 1 * dT (A' ∪ Os') v) =
      monomial (ind A + ind A') 1 * (dT (A ∪ Os) u * dT (A' ∪ Os') v) := by
    rw [← mul_one (1 : Free I J O → Bit), ← monomial_mul]; ring
  rw [e]
  exact (good_dT_mul_dT u v h _ _).monomial_mul _

end Kintali
