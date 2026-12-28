import Kintali.ExtAlg
import Kintali.Families

/-!
# Lemma 2.1, "Extending the derivative orders" (assembled) and its iteration

`ext_step`: if `u' ∂^{T'} v` is good at `d` for all `u' ∈ 𝒰` and `|T'| ≤ h` (`h ≥ 64(b+1)`),
then the same holds at `2Nd + 1` for `|T| ≤ h + ⌊h/64⌋`, `N = 2^b`.  `ext_iter` iterates
this until every subset of the `q` variables is covered.
-/

noncomputable section
namespace Kintali
open Finset MvPolynomial

variable {I J O σ : Type} [DecidableEq σ] [DecidableEq J]

local notation "RYp" => MvPolynomial σ (Free I J O → Bit)

theorem LinP.sum {B : (I → Bit) → (J → Bit) → O → Bit} {ι : Type} (s : Finset ι)
    (p : ι → RYp) (h : ∀ i ∈ s, LinP B (p i)) : LinP B (∑ i ∈ s, p i) :=
  CW.sum s p h

theorem ext_step (B : (I → Bit) → (J → Bit) → O → Bit) (d h b : ℕ) (hb : 1 ≤ b)
    (hh : 64 * (b + 1) ≤ h) (𝒰 : Set RYp)
    (hUlin : ∀ u ∈ 𝒰, LinP B u)
    (hUdeg : ∀ u ∈ 𝒰, ∀ f ∈ u.support, ∀ i, f i < 2 ^ b)
    (hUcov : ∀ j : J, ∃ u ∈ 𝒰, ∃ ν : σ →₀ ℕ, u.coeff ν = fun ω => ω.2.1 j)
    (v : RYp)
    (hgood : ∀ u' ∈ 𝒰, ∀ T' : Finset σ, T'.card ≤ h → GoodP B d (u' * dT T' v)) :
    ∀ u' ∈ 𝒰, ∀ T : Finset σ, T.card ≤ h + h / 64 →
      GoodP B (2 * 2 ^ b * d + 1) (u' * dT T v) := by
  intro u hu T hT
  by_cases hTh : T.card ≤ h
  · exact (hgood u hu T hTh).mono_d (by nlinarith [Nat.one_le_two_pow (n := b)])
  push Not at hTh
  set κ := h / 64 with hκ
  have hκb : b + 1 ≤ κ := by rw [hκ]; omega
  set n := 2 * 2 ^ b - 1 with hn
  have hn1 : n + 1 = 2 * 2 ^ b := by have := Nat.one_le_two_pow (n := b); omega
  have hnκ : n ≤ 2 ^ κ := by
    have : 2 * 2 ^ b ≤ 2 ^ κ := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hκb
    omega
  obtain ⟨F, hFsub, hFbig, hFdiff, hFodd, hFpar⟩ :=
    families_exist κ n (by omega) hnκ T (by omega)
  obtain ⟨hA, hB⟩ := ext_algebra B d h κ n 𝒰 u v hu T (by omega) F hFsub hFbig
    (fun a a' c hc c' hc' hne => by have := hFdiff a a' c hc c' hc' hne; omega)
    hFodd hFpar hgood
  exact det_step B b d n hn1 𝒰 hUlin hUdeg hUcov
    (fun a => ∑ c ∈ F a, dT c u) (fun a' => ∑ c ∈ F a', dT (T \ c) v) (u * dT T v)
    (fun a => LinP.sum _ _ fun c _ => (hUlin u hu).dT c) hB hA

/-- `h ↦ h + ⌊h/64⌋`. -/
def grow (h : ℕ) : ℕ := h + h / 64

theorem grow_mono {a b : ℕ} (h : a ≤ b) : grow a ≤ grow b := by
  unfold grow; have := Nat.div_le_div_right (c := 64) h; omega

theorem grow_ge (h : ℕ) : h ≤ grow h := by unfold grow; omega

theorem grow_iter_ge (h k : ℕ) : h ≤ grow^[k] h := by
  induction k generalizing h with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (grow_ge h).trans (ih _)

theorem grow_129 {h : ℕ} (hh : 64 ≤ h) : 129 * h ≤ 128 * grow h := by unfold grow; omega

theorem grow_iter_mul {h : ℕ} (hh : 64 ≤ h) (k : ℕ) : 129 ^ k * h ≤ 128 ^ k * grow^[k] h := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (h := grow h) ((hh).trans (grow_ge h))
    calc 129 ^ (k + 1) * h = 129 ^ k * (129 * h) := by ring
      _ ≤ 129 ^ k * (128 * grow h) := Nat.mul_le_mul_left _ (grow_129 hh)
      _ = 128 * (129 ^ k * grow h) := by ring
      _ ≤ 128 * (128 ^ k * grow^[k] (grow h)) := Nat.mul_le_mul_left _ h1
      _ = 128 ^ (k + 1) * grow^[k] (grow h) := by ring

theorem grow_double {h : ℕ} (hh : 64 ≤ h) : 2 * h ≤ grow^[128] h := by
  have h1 := grow_iter_mul hh 128
  have h2 : 2 * 128 ^ 128 ≤ 129 ^ 128 := by norm_num
  have : 2 * 128 ^ 128 * h ≤ 128 ^ 128 * grow^[128] h :=
    (Nat.mul_le_mul_right h h2).trans h1
  have hp : 0 < 128 ^ 128 := by positivity
  nlinarith

theorem grow_reach {h : ℕ} (hh : 64 ≤ h) (r : ℕ) : 2 ^ r * h ≤ grow^[128 * r] h := by
  induction r generalizing h with
  | zero => simp
  | succ r ih =>
    rw [show 128 * (r + 1) = 128 * r + 128 by ring, Function.iterate_add_apply]
    have h1 := grow_double hh
    have h2 := ih (h := grow^[128] h) (hh.trans ((grow_iter_ge h 128)))
    calc 2 ^ (r + 1) * h = 2 ^ r * (2 * h) := by ring
      _ ≤ 2 ^ r * grow^[128] h := Nat.mul_le_mul_left _ h1
      _ ≤ _ := h2

/-- The goodness parameter after `k` extension steps. -/
def dIter (N d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => 2 * N * dIter N d k + 1

theorem dIter_bound (N d : ℕ) (hN : 1 ≤ N) (k : ℕ) : dIter N d k + 1 ≤ (2 * N) ^ k * (d + 1) := by
  induction k with
  | zero => simp [dIter]
  | succ k ih =>
    simp only [dIter, pow_succ]
    nlinarith

/-- Iterating the extension: all derivative orders up to `grow^[k] h`. -/
theorem ext_iter (B : (I → Bit) → (J → Bit) → O → Bit) (d h b : ℕ) (hb : 1 ≤ b)
    (hh : 64 * (b + 1) ≤ h) (𝒰 : Set RYp)
    (hUlin : ∀ u ∈ 𝒰, LinP B u)
    (hUdeg : ∀ u ∈ 𝒰, ∀ f ∈ u.support, ∀ i, f i < 2 ^ b)
    (hUcov : ∀ j : J, ∃ u ∈ 𝒰, ∃ ν : σ →₀ ℕ, u.coeff ν = fun ω => ω.2.1 j)
    (v : RYp)
    (hgood : ∀ u' ∈ 𝒰, ∀ T' : Finset σ, T'.card ≤ h → GoodP B d (u' * dT T' v)) (k : ℕ) :
    ∀ u' ∈ 𝒰, ∀ T : Finset σ, T.card ≤ grow^[k] h →
      GoodP B (dIter (2 ^ b) d k) (u' * dT T v) := by
  induction k with
  | zero => simpa [dIter] using hgood
  | succ k ih =>
    intro u hu T hT
    rw [Function.iterate_succ_apply'] at hT
    exact ext_step B (dIter (2 ^ b) d k) (grow^[k] h) b hb
      (hh.trans (grow_iter_ge h k)) 𝒰 hUlin hUdeg hUcov v ih u hu T hT

end Kintali
