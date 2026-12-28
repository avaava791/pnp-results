import Kintali.DetStep
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Lemma 2.1: the operators `∂^T` in characteristic two

`dT T = ∏_{i ∈ T} ∂/∂Y_i` on polynomial-valued functions.  We prove the facts the paper
uses: `∂_i² = 0` ("a repeated derivative is zero because `j(j-1) = 0` in F₂"), the
composition rule, the characteristic-two Leibniz identity
`(∂^c u) v = ∑_{R ⊆ c} ∂^R (u ∂^{c∖R} v)`, and that `∂^T` preserves goodness
("these fixed linear operators … preserve goodness").
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {I J O σ : Type} [DecidableEq σ]

local notation "RYp" => MvPolynomial σ (Free I J O → Bit)

theorem two_eq_zero_fun : (2 : Free I J O → Bit) = 0 := by
  funext ω; show (2 : Bit) = 0; decide

theorem mul_cast_succ (c : Free I J O → Bit) (k : ℕ) :
    c * ((k : Free I J O → Bit) + 1) = ((k + 1 : ℕ) : Bit) • c := by
  funext ω; simp [mul_comm]

/-- `∂_i ∂_i = 0` in characteristic two. -/
theorem pderiv_pderiv_self (i : σ) (p : RYp) : pderiv i (pderiv i p) = 0 := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_pderiv, coeff_pderiv, MvPolynomial.coeff_zero, mul_cast_succ, mul_cast_succ,
    smul_smul]
  have h : (m + Finsupp.single i 1 : σ →₀ ℕ) i = m i + 1 := by simp
  rw [h]
  have hev : Even ((m i + 1) * (m i + 1 + 1)) := Nat.even_mul_succ_self _
  have : (((m i + 1 : ℕ) : Bit) * ((m i + 1 + 1 : ℕ) : Bit)) = 0 := by
    rw [← Nat.cast_mul]
    obtain ⟨k, hk⟩ := hev
    rw [hk, Nat.cast_add, ← two_mul]
    rw [show (2 : Bit) = 0 by decide, zero_mul]
  rw [this, zero_smul]
  try rfl

/-- Partial derivatives commute (proved here so that the file builds with older Mathlib too). -/
theorem pderiv_comm' {R : Type} [CommSemiring R] (i j : σ) (p : MvPolynomial σ R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have hX : ∀ a b : σ, pderiv a (X b : MvPolynomial σ R) = if b = a then 1 else 0 := by
    intro a b
    by_cases h : b = a
    · subst h; simp
    · rw [pderiv_X_of_ne h, if_neg h]
  have hXX : ∀ a b c : σ, pderiv a (pderiv b (X c : MvPolynomial σ R)) = 0 := by
    intro a b c; rw [hX]; split <;> simp
  induction p using MvPolynomial.induction_on
  · simp
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p k hp
    simp only [pderiv_mul, map_add, hXX, mul_zero, add_zero, hp]
    ring

/-- The derivatives commute as linear maps. -/
theorem pderiv_commute (i j : σ) :
    Commute ((pderiv i : Derivation (Free I J O → Bit) RYp RYp).toLinearMap :
      Module.End (Free I J O → Bit) RYp)
      (pderiv j : Derivation (Free I J O → Bit) RYp RYp).toLinearMap := by
  refine LinearMap.ext fun p => ?_
  change pderiv i (pderiv j p) = pderiv j (pderiv i p)
  exact pderiv_comm' i j p

/-- The derivative maps as a family of linear maps. -/
abbrev dI (i : σ) : Module.End (Free I J O → Bit) RYp :=
  (pderiv i : Derivation (Free I J O → Bit) RYp RYp).toLinearMap

theorem dI_comm (T : Finset σ) :
    (T : Set σ).Pairwise (Function.onFun Commute (dI (I := I) (J := J) (O := O))) :=
  fun i _ j _ _ => pderiv_commute i j

/-- `∂^T`. -/
def dT (T : Finset σ) : Module.End (Free I J O → Bit) RYp :=
  T.noncommProd dI (dI_comm T)

theorem dT_empty (p : RYp) : dT (∅ : Finset σ) p = p := by
  rw [dT, noncommProd_empty]; rfl

theorem dT_insert {T : Finset σ} {i : σ} (hi : i ∉ T) (p : RYp) :
    dT (insert i T) p = pderiv i (dT T p) := by
  have := noncommProd_insert_of_notMem T i (dI (I := I) (J := J) (O := O))
    (dI_comm (I := I) (J := J) (O := O) (insert i T)) hi
  rw [dT, this]
  rfl

theorem pderiv_dT_comm (i : σ) (T : Finset σ) (p : RYp) :
    pderiv i (dT T p) = dT T (pderiv i p) := by
  induction T using Finset.induction_on with
  | empty => simp [dT_empty]
  | insert j T hj ih => rw [dT_insert hj, dT_insert hj, pderiv_comm', ih]

theorem pderiv_dT_of_mem {i : σ} {T : Finset σ} (hi : i ∈ T) (p : RYp) :
    pderiv i (dT T p) = 0 := by
  rw [← insert_erase hi, dT_insert (notMem_erase i T), pderiv_pderiv_self]

/-- Composition: `∂^A ∂^B = ∂^{A ∪ B}` if `A, B` are disjoint, and `0` otherwise. -/
theorem dT_dT (A B : Finset σ) (p : RYp) :
    dT A (dT B p) = if Disjoint A B then dT (A ∪ B) p else 0 := by
  induction A using Finset.induction_on with
  | empty => rw [dT_empty, if_pos (disjoint_empty_left _), empty_union]
  | insert i A hi ih =>
    rw [dT_insert hi, ih]
    by_cases hd : Disjoint A B
    · rw [if_pos hd]
      by_cases hiB : i ∈ B
      · rw [if_neg (fun h => (disjoint_insert_left.mp h).1 hiB),
          pderiv_dT_of_mem (mem_union_right _ hiB)]
      · rw [if_pos (disjoint_insert_left.mpr ⟨hiB, hd⟩), insert_union,
          dT_insert (fun h => (mem_union.mp h).elim hi hiB)]
    · rw [if_neg hd, if_neg (fun h => hd (disjoint_of_subset_left (subset_insert _ _) h)),
        map_zero]

/-- `∂_i (u v) + u ∂_i v = (∂_i u) v` in characteristic two. -/
theorem pderiv_mul_char2 (i : σ) (u v : RYp) :
    (pderiv i u) * v = pderiv i (u * v) + u * pderiv i v := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h2 : (2 : RYp) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (σ := σ) (R := Free I J O → Bit)) 2, two_eq_zero_fun,
      map_zero]
  linear_combination (-(u * pderiv i v)) * h2

/-- The characteristic-two Leibniz identity `(∂^c u) v = ∑_{R ⊆ c} ∂^R (u ∂^{c∖R} v)`. -/
theorem leibniz_dT (c : Finset σ) (u v : RYp) :
    (dT c u) * v = ∑ R ∈ c.powerset, dT R (u * dT (c \ R) v) := by
  induction c using Finset.induction_on generalizing v with
  | empty => rw [dT_empty, powerset_empty, sum_singleton, dT_empty, empty_sdiff, dT_empty]
  | insert i c hi ih =>
    rw [dT_insert hi, pderiv_mul_char2, ih, ih, map_sum, sum_powerset_insert hi, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun R hR => ?_
      have hiR : i ∉ R := fun h => hi (mem_powerset.mp hR h)
      rw [insert_sdiff_of_notMem _ hiR, dT_insert (fun h => hi (mem_sdiff.mp h).1),
        pderiv_dT_comm]
    · refine sum_congr rfl fun R hR => ?_
      have hiR : i ∉ R := fun h => hi (mem_powerset.mp hR h)
      have e : insert i c \ insert i R = c \ R := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, fun h => h.elim (fun h' => hi (h' ▸ h1)) h2⟩
      rw [dT_insert hiR, e]

variable [DecidableEq J]

/-- `∂_i` preserves goodness. -/
theorem GoodP.pderiv {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {p : RYp}
    (h : GoodP B d p) (i : σ) : GoodP B d (pderiv i p) := by
  intro m
  rw [coeff_pderiv, mul_cast_succ]
  exact Good.smul _ (h _)

/-- `∂^T` preserves goodness. -/
theorem GoodP.dT {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {p : RYp}
    (h : GoodP B d p) (T : Finset σ) : GoodP B d (dT T p) := by
  induction T using Finset.induction_on with
  | empty => rwa [dT_empty]
  | insert i T hi ih => rw [dT_insert hi]; exact ih.pderiv i

theorem GoodP.add {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {p q : RYp}
    (hp : GoodP B d p) (hq : GoodP B d q) : GoodP B d (p + q) := fun m => by
  rw [MvPolynomial.coeff_add]; exact (hp m).add (hq m)

theorem GoodP.zero {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} :
    GoodP B d (0 : RYp) := fun m => by simpa using (Good.zero (B := B) (d := d))

theorem GoodP.sum {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {ι : Type} (s : Finset ι)
    (p : ι → RYp) (h : ∀ i ∈ s, GoodP B d (p i)) : GoodP B d (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GoodP.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem GoodP.smul {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {p : RYp} (c : Bit)
    (h : GoodP B d p) : GoodP B d (c • p) := fun m => by
  simpa using Good.smul c (h m)

theorem GoodP.mono_d {B : (I → Bit) → (J → Bit) → O → Bit} {d d' : ℕ} {p : RYp}
    (h : GoodP B d p) (le : d ≤ d') : GoodP B d' p := fun m => (h m).mono_d le

/-- `∂^T` preserves linearity in `y`. -/
theorem LinP.dT {B : (I → Bit) → (J → Bit) → O → Bit} {p : RYp} (h : LinP B p)
    (T : Finset σ) : LinP B (dT T p) := by
  induction T using Finset.induction_on with
  | empty => rwa [dT_empty]
  | insert i T hi ih =>
    rw [dT_insert hi]
    intro m
    rw [coeff_pderiv, mul_cast_succ]
    exact Submodule.smul_mem _ _ (ih _)

end Kintali
