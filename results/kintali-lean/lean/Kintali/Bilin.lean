import Kintali.Short
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Lemma 2.1: the short map is bilinear by coefficients

`Bmap_eq_sum`: `Bmap x y o = ∑_{a,a'} bcoef o a a' · x_a · y_{a'}`.
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {σ : Type} [DecidableEq σ] [Fintype σ] {b h₀ : ℕ}

local notation "FS" => Free (Jb σ b) (Jb σ b) (Ob σ b h₀)
local notation "RYp" => MvPolynomial σ (FS → Bit)

/-- Linear forms in `x`. -/
def XL : Submodule Bit (FS → Bit) :=
  Submodule.span Bit (Set.range fun a : Jb σ b => fun ω : FS => ω.1 a)
/-- Linear forms in `y`. -/
def YL : Submodule Bit (FS → Bit) :=
  Submodule.span Bit (Set.range fun a : Jb σ b => fun ω : FS => ω.2.1 a)
/-- Constants. -/
def KL : Submodule Bit (FS → Bit) := Submodule.span Bit {1}
/-- Bilinear forms. -/
def BL : Submodule Bit (FS → Bit) :=
  Submodule.span Bit (Set.range fun p : Jb σ b × Jb σ b => fun ω : FS => ω.1 p.1 * ω.2.1 p.2)

theorem KL_mul {a c : FS → Bit} (ha : a ∈ (KL : Submodule Bit (FS → Bit)))
    (hc : c ∈ (XL : Submodule Bit (FS → Bit))) : a * c ∈ (XL : Submodule Bit (FS → Bit)) := by
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ k hc

theorem YL_mul {a c : FS → Bit} (ha : a ∈ (YL : Submodule Bit (FS → Bit)))
    (hc : c ∈ (XL : Submodule Bit (FS → Bit))) : a * c ∈ (BL : Submodule Bit (FS → Bit)) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a', rfl⟩ := ha
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨a'', rfl⟩ := hc
      refine Submodule.subset_span ⟨(a'', a'), ?_⟩
      funext ω; simp [mul_comm]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add c c' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
    | smul k c _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ k h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a a' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | smul k a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ k h

theorem cw_XL_X0 : CW (XL : Submodule Bit (FS → Bit)) (X0 b h₀) :=
  CW.sum _ _ fun a _ => CW.monomial (Submodule.subset_span (Set.mem_range_self a)) _

theorem cw_YL_Y0 : CW (YL : Submodule Bit (FS → Bit)) (Y0 b h₀) :=
  CW.sum _ _ fun a _ => CW.monomial (Submodule.subset_span (Set.mem_range_self a)) _

theorem cw_XL_Paux (Ss : ℕ → Finset σ) (k : ℕ) :
    CW (XL : Submodule Bit (FS → Bit)) (Paux b h₀ Ss k) := by
  induction k with
  | zero => exact cw_XL_X0
  | succ k ih =>
    simp only [Paux, Eop]
    refine CW.sum _ _ fun ρ _ => ?_
    exact CW.mul (fun _ ha _ hc => KL_mul ha hc)
      (CW.monomial (Submodule.mem_span_singleton_self _) ρ) (((ih.sec' _ ρ).dT' _).expand' _)

theorem cw_BL_out (Ss : ℕ → Finset σ) :
    CW (BL : Submodule Bit (FS → Bit)) (Y0 b h₀ * Pl b h₀ Ss 0) :=
  CW.mul (fun _ ha _ hc => YL_mul ha hc) cw_YL_Y0 (cw_XL_Paux Ss _)

/-- The coefficients of the bilinear map. -/
def bcoef (o : Ob σ b h₀) : Jb σ b × Jb σ b → Bit :=
  Classical.choose ((Submodule.mem_span_range_iff_exists_fun (R := Bit)).mp
    (cw_BL_out (σ := σ) (b := b) (h₀ := h₀) (SsOf b h₀ o.1) (toE o.2)))

theorem Bmap_eq_sum (x y : Jb σ b → Bit) (o : Ob σ b h₀) :
    Bmap b h₀ x y o = ∑ a, ∑ a', bcoef o (a, a') * x a * y a' := by
  have h : ∑ p, bcoef o p • (fun ω : FS => ω.1 p.1 * ω.2.1 p.2) =
      (Y0 b h₀ * Pl b h₀ (SsOf b h₀ o.1) 0).coeff (toE o.2) :=
    Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun (R := Bit)).mp
      (cw_BL_out (σ := σ) (b := b) (h₀ := h₀) (SsOf b h₀ o.1) (toE o.2)))
  unfold Bmap
  rw [← h, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Kintali
