import Kintali.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic

/-!
# Counting lemmas for the random linear maps of Lemma 2.1

* `dot`: the bit dot product; `exists_dot_single`, `exists_dot_pair`: solvability of one or
  two independent dot-product equations.
* `card_preimage_of_surj`: a surjective additive map has equal fibers, so the preimage of
  `S` has `|S| · |G| / |target|` elements.
* `weight_bound`: functions `s : τ → Bit × Bit` with at most `e` values `(1,0)` number at
  most `2^e (7/2)^{|τ|}` (Markov's inequality applied to `2^{-Z}`, as a count).
-/

noncomputable section
namespace Kintali
open Finset

/-- The bit dot product. -/
def dot {κ : ℕ} (x z : Fin κ → Bit) : Bit := ∑ k, x k * z k

theorem dot_add_left {κ : ℕ} (x x' z : Fin κ → Bit) : dot (x + x') z = dot x z + dot x' z := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_zero_left {κ : ℕ} (z : Fin κ → Bit) : dot 0 z = 0 := by simp [dot]

theorem dot_zero_right {κ : ℕ} (x : Fin κ → Bit) : dot x 0 = 0 := by simp [dot]

theorem dot_smul_left {κ : ℕ} (b : Bit) (x z : Fin κ → Bit) : dot (b • x) z = b * dot x z := by
  simp [dot, mul_sum, mul_assoc]

theorem dot_single {κ : ℕ} (k : Fin κ) (z : Fin κ → Bit) : dot (Pi.single k 1) z = z k := by
  simp [dot, Pi.single_apply]

theorem ne_zero_exists_one {κ : ℕ} {z : Fin κ → Bit} (hz : z ≠ 0) : ∃ k, z k = 1 := by
  by_contra h
  push Not at h
  exact hz (funext fun k => (bit01 _).resolve_right (h k))

theorem exists_dot_single {κ : ℕ} {z : Fin κ → Bit} (hz : z ≠ 0) : ∃ e, dot e z = 1 := by
  obtain ⟨k, hk⟩ := ne_zero_exists_one hz
  exact ⟨Pi.single k 1, by rw [dot_single, hk]⟩

/-- For distinct nonzero `z, z'` there is `e` with `e·z = 1` and `e·z' = 0`. -/
theorem exists_dot_pair {κ : ℕ} {z z' : Fin κ → Bit} (hz : z ≠ 0) (hzz : z ≠ z') :
    ∃ e, dot e z = 1 ∧ dot e z' = 0 := by
  by_cases h : ∃ k, z k = 1 ∧ z' k = 0
  · obtain ⟨k, hk, hk'⟩ := h
    exact ⟨Pi.single k 1, by rw [dot_single, hk], by rw [dot_single, hk']⟩
  · push Not at h
    obtain ⟨k, hk⟩ : ∃ k, z k ≠ z' k := by
      by_contra hc; push Not at hc; exact hzz (funext hc)
    have hk0 : z k = 0 := by
      rcases bit01 (z k) with h0 | h1
      · exact h0
      · exact absurd (h k h1) (by rcases bit01 (z' k) with h' | h' <;> simp_all)
    have hk1 : z' k = 1 := by
      rcases bit01 (z' k) with h' | h'
      · exact absurd (hk0.trans h'.symm) hk
      · exact h'
    obtain ⟨j, hj⟩ := ne_zero_exists_one hz
    have hj' : z' j = 1 := by
      rcases bit01 (z' j) with h' | h'
      · exact absurd h' (h j hj)
      · exact h'
    refine ⟨Pi.single j 1 + Pi.single k 1, ?_, ?_⟩
    · rw [dot_add_left, dot_single, dot_single, hj, hk0]; decide
    · rw [dot_add_left, dot_single, dot_single, hj', hk1]; decide

/-- A surjective additive map: the preimage of `S` times the size of the target is `|S|`
times the size of the source. -/
theorem card_preimage_of_surj {G M : Type} [AddGroup G] [Fintype G] [AddMonoid M] [Fintype M]
    [DecidableEq M] (f : G →+ M) (hf : Function.Surjective f) (S : Finset M) :
    (univ.filter (fun g => f g ∈ S)).card * Fintype.card M = S.card * Fintype.card G := by
  classical
  set c := (univ.filter (fun g => f g = 0)).card with hc
  have hfib : ∀ y, (univ.filter (fun g => f g = y)).card = c := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have h1 : (univ.filter (fun g => f g ∈ S)).card = S.card * c := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun g => f g ∈ S) (t := S) (f := f)
      (fun g hg => (mem_filter.mp hg).2)]
    rw [sum_congr rfl fun y hy => ?_, sum_const, smul_eq_mul]
    rw [filter_filter]
    have : ∀ g, (f g ∈ S ∧ f g = y) ↔ f g = y := fun g =>
      ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
    simp only [this]
    exact hfib y
  have h2 : Fintype.card G = Fintype.card M * c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    simp only [hfib, sum_const, card_univ, smul_eq_mul]
  rw [h1, h2]; ring

/-- The weight bound: `#{s : at most e values (1,0)} · 2^m ≤ 2^e · 7^m`. -/
theorem weight_bound {τ : Type} [Fintype τ] [DecidableEq τ] (e : ℕ) :
    (univ.filter (fun s : τ → Bit × Bit =>
      (univ.filter (fun t => s t = (1, 0))).card ≤ e)).card * 2 ^ Fintype.card τ ≤
      2 ^ e * 7 ^ Fintype.card τ := by
  classical
  let w : Bit × Bit → ℕ := fun b => if b = (1, 0) then 1 else 2
  have hw : ∑ b : Bit × Bit, w b = 7 := by decide
  have hprod : ∀ s : τ → Bit × Bit, ∏ t, w (s t) =
      2 ^ (Fintype.card τ - (univ.filter (fun t => s t = (1, 0))).card) := by
    intro s
    rw [← prod_filter_mul_prod_filter_not univ (fun t => s t = (1, 0))]
    rw [prod_congr rfl (fun t ht => (show w (s t) = 1 by simp [w, (mem_filter.mp ht).2])),
      prod_congr rfl (fun t ht => (show w (s t) = 2 by simp [w, (mem_filter.mp ht).2]))]
    rw [prod_const_one, one_mul, prod_const, filter_not, card_sdiff_of_subset (filter_subset _ _),
      card_univ]
  have htot : ∑ s : τ → Bit × Bit, ∏ t, w (s t) = 7 ^ Fintype.card τ := by
    rw [← Fintype.prod_sum (fun _ b => w b), prod_const, hw, card_univ]
  calc (univ.filter _).card * 2 ^ Fintype.card τ
      = ∑ s ∈ univ.filter (fun s : τ → Bit × Bit =>
          (univ.filter (fun t => s t = (1, 0))).card ≤ e), 2 ^ Fintype.card τ := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ s ∈ univ.filter (fun s : τ → Bit × Bit =>
          (univ.filter (fun t => s t = (1, 0))).card ≤ e), 2 ^ e * ∏ t, w (s t) := by
        refine sum_le_sum fun s hs => ?_
        have hk := (mem_filter.mp hs).2
        have hle : (univ.filter (fun t => s t = (1, 0))).card ≤ Fintype.card τ :=
          (card_filter_le _ _).trans (by rw [card_univ])
        rw [hprod, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ s : τ → Bit × Bit, 2 ^ e * ∏ t, w (s t) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = 2 ^ e * 7 ^ Fintype.card τ := by rw [← mul_sum, htot]

/-- `2^{8κ} 7^m < 8^m` for `m ≥ 64 κ`, `κ ≥ 1`. -/
theorem final_ineq {κ m : ℕ} (hκ : 1 ≤ κ) (hm : 64 * κ ≤ m) :
    2 ^ (8 * κ) * 7 ^ m < 8 ^ m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 64 * κ + r := ⟨m - 64 * κ, by omega⟩
  have hb : 2 ^ 8 * 7 ^ 64 < 8 ^ 64 := by decide
  have h1 : (2 ^ 8 * 7 ^ 64) ^ κ < (8 ^ 64) ^ κ :=
    Nat.pow_lt_pow_left hb (by omega)
  have h2 : 7 ^ r ≤ 8 ^ r := Nat.pow_le_pow_left (by omega) r
  have e1 : 2 ^ (8 * κ) * 7 ^ (64 * κ + r) = (2 ^ 8 * 7 ^ 64) ^ κ * 7 ^ r := by
    rw [pow_add, pow_mul, pow_mul, mul_pow, mul_assoc]
  have e2 : 8 ^ (64 * κ + r) = (8 ^ 64) ^ κ * 8 ^ r := by rw [pow_add, pow_mul]
  rw [e1, e2]
  exact Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos (by norm_num) r)

end Kintali
