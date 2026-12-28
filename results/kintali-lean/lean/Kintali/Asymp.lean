import Kintali.Bilin
import Kintali.Restrict
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Lemma 2.1 in its asymptotic form

The finite statement `short_exposing` gives, for every `b`, a bilinear map on `2^{bq}` bits with
`(q+1)^{h₀ b} 2^{(b+1)q}` outputs that is `γ`-exposing with `γ ≤ (2q)^{128 b (b+1)}`.
Taking `q ≈ log₂ N / b` and `b = 2K` with `1/K ≤ ε`, restricting the inputs to `N` bits gives
the statement of the paper's Lemma 2.1 (Fortnow's `ShortLemma`): `γ ≤ N^ε` and at most
`N^{1+ε}` outputs.
-/

noncomputable section
namespace Kintali
open Finset

/-! ## Counting -/

theorem sum_pow_le_succ_pow (n h : ℕ) : ∑ k ∈ range (h + 1), n ^ k ≤ (n + 1) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, pow_succ (n + 1)]
    have : n ^ (h + 1) ≤ (n + 1) ^ h * n := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) h)
    nlinarith

theorem card_small_sets (σ : Type) [Fintype σ] [DecidableEq σ] (h : ℕ) :
    Fintype.card {S : Finset σ // S.card ≤ h} ≤ (Fintype.card σ + 1) ^ h := by
  rw [Fintype.card_subtype]
  have hsub : (univ.filter fun S : Finset σ => S.card ≤ h) ⊆
      (range (h + 1)).biUnion fun k => (univ : Finset σ).powersetCard k := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨S.card, by omega, subset_univ _, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine le_trans ?_ (sum_pow_le_succ_pow (Fintype.card σ) h)
  refine sum_le_sum fun k _ => ?_
  rw [card_powersetCard, card_univ]
  exact Nat.choose_le_pow _ _

theorem card_Ob (q b h₀ : ℕ) :
    Fintype.card (Ob (Fin q) b h₀) ≤ (q + 1) ^ (h₀ * b) * 2 ^ ((b + 1) * q) := by
  simp only [Ob, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  refine Nat.mul_le_mul ?_ (by rw [← pow_mul])
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ b
  simpa using card_small_sets (Fin q) h₀

/-! ## Polynomial against exponential -/

theorem poly_le_two_pow (A c : ℕ) : ∃ M, ∀ m ≥ M, A * (m + 2) ^ c ≤ 2 ^ m := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt c (one_lt_two : (1 : ℝ) < 2)
  set D : ℝ := A * 2 ^ c + 1 with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < 1 / D)))
  refine ⟨max M 2, fun m hm => ?_⟩
  have h1 := hM m (le_of_max_le_left hm)
  have hm2 : 2 ≤ m := le_of_max_le_right hm
  have h2pos : (0 : ℝ) < 2 ^ m := by positivity
  have h3 : D * (m : ℝ) ^ c < 2 ^ m := by
    rw [div_lt_div_iff₀ h2pos hDpos] at h1; linarith
  have h4 : ((m : ℝ) + 2) ^ c ≤ 2 ^ c * (m : ℝ) ^ c := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have h5 : (A : ℝ) * ((m : ℝ) + 2) ^ c ≤ 2 ^ m := by
    have hA : (0 : ℝ) ≤ A := by positivity
    calc (A : ℝ) * ((m : ℝ) + 2) ^ c ≤ A * (2 ^ c * (m : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left h4 hA
      _ ≤ D * (m : ℝ) ^ c := by
          rw [hD, ← mul_assoc]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) c]
      _ ≤ 2 ^ m := h3.le
  exact_mod_cast h5

/-! ## Natural-number form -/

theorem m_lt_mul_div_succ (m b : ℕ) (hb : 0 < b) : m < b * (m / b + 1) := by
  have h1 := Nat.div_add_mod m b
  have h2 := Nat.mod_lt m hb
  rw [Nat.mul_add, mul_one]; omega

/-- `γ` from the finite lemma, bounded by a power of `2q`. -/
theorem gamma_le (b q : ℕ) (hq : 1 ≤ q) :
    dlev b (Nat.clog 2 q) b + 1 ≤ (2 * q) ^ (128 * b * (b + 1)) := by
  refine (dlev_bound b (Nat.clog 2 q) b).trans ?_
  have hr : 2 ^ Nat.clog 2 q ≤ 2 * q := by
    rcases Nat.lt_or_ge 1 q with h | h
    · have : 2 ^ (Nat.clog 2 q).pred < q := by
        first | exact Nat.pow_pred_clog_lt_self 2 h | exact Nat.pow_pred_clog_lt_self one_lt_two h
      have hc : 1 ≤ Nat.clog 2 q := Nat.succ_le_of_lt (Nat.clog_pos one_lt_two h)
      calc 2 ^ Nat.clog 2 q = 2 * 2 ^ (Nat.clog 2 q).pred := by
            rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
        _ ≤ 2 * q := by omega
    · have : q = 1 := by omega
      subst this; simp
  calc (2 * 2 ^ b) ^ (128 * Nat.clog 2 q * b) = (2 ^ Nat.clog 2 q) ^ (128 * b * (b + 1)) := by
        rw [← pow_succ', ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (2 * q) ^ (128 * b * (b + 1)) := Nat.pow_le_pow_left hr _

/-! ## Lemma 2.1 (Fortnow's `ShortLemma`) -/

theorem short_lemma : ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    ∃ (γ : ℕ) (O : Type) (_ : Fintype O) (c : O → Fin N → Fin N → Bit),
      1 ≤ γ ∧ (γ : ℝ) ≤ (N : ℝ) ^ ε ∧ (Fintype.card O : ℝ) ≤ (N : ℝ) ^ (1 + ε) ∧
      Exposing (fun x y o => ∑ i, ∑ j, c o i j * x i * y j) γ := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  have hKε : (K : ℝ)⁻¹ ≤ ε := by
    rw [inv_le_comm₀ (by exact_mod_cast hKpos) hε]; rw [one_div] at hK; exact hK.le
  set b := 2 * K with hbdef
  have hb : 1 ≤ b := by omega
  set h₀ := 64 * (b + 1)
  obtain ⟨M₁, hM₁⟩ := poly_le_two_pow (2 * 2 ^ (128 * b * (b + 1) * K))
    (128 * b * (b + 1) * K)
  obtain ⟨M₂, hM₂⟩ := poly_le_two_pow (2 ^ ((b + 2) + b * (b + 1))) (h₀ * b * (2 * K))
  refine ⟨2 ^ (max M₁ M₂ + 1) + 2, fun N hN => ?_⟩
  have hN1 : 1 < N := by have := Nat.one_le_two_pow (n := max M₁ M₂ + 1); omega
  have hmM : max M₁ M₂ + 1 ≤ Nat.clog 2 N := by
    rw [← Nat.clog_pow 2 (max M₁ M₂ + 1) one_lt_two]
    exact Nat.clog_mono_right 2 (by omega)
  obtain ⟨p, hp⟩ : ∃ p, Nat.clog 2 N = p + 1 := ⟨Nat.clog 2 N - 1, by omega⟩
  rw [hp] at hmM
  have hpN : 2 ^ p < N := by
    have : 2 ^ (Nat.clog 2 N).pred < N := by
      first | exact Nat.pow_pred_clog_lt_self 2 hN1 | exact Nat.pow_pred_clog_lt_self one_lt_two hN1
    rwa [hp] at this
  have hNm : N ≤ 2 ^ (p + 1) := by rw [← hp]; exact Nat.le_pow_clog one_lt_two N
  set q := (p + 1) / b + 1 with hqdef
  have hq1 : 1 ≤ q := Nat.le_add_left _ _
  have hbq : p + 1 < b * q := m_lt_mul_div_succ (p + 1) b (by omega)
  have hqm : q ≤ p + 2 := by
    have := Nat.div_le_self (p + 1) b; omega
  -- the embedding of the `N` input bits
  have hcard : N ≤ Fintype.card (Jb (Fin q) b) := by
    simp only [Jb, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    calc N ≤ 2 ^ (p + 1) := hNm
      _ ≤ 2 ^ (b * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let e : Fin N ↪ Jb (Fin q) b :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin (Jb (Fin q) b)).symm.toEmbedding
  set γ := dlev b (Nat.clog 2 q) b + 1 with hγ
  refine ⟨γ, Ob (Fin q) b h₀, inferInstance, fun o i j => bcoef o (e i, e j), by omega,
    ?_, ?_, ?_⟩
  · -- `γ^K ≤ N`
    have hγK : γ ^ K ≤ N := by
      have h1 : γ ^ K ≤ (2 * q) ^ (128 * b * (b + 1) * K) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (gamma_le b q hq1) K
      have h2 : (2 * q) ^ (128 * b * (b + 1) * K) ≤ 2 ^ p := by
        have := hM₁ p (by omega)
        have h3 : (2 * q) ^ (128 * b * (b + 1) * K) ≤
            2 ^ (128 * b * (b + 1) * K) * (p + 2) ^ (128 * b * (b + 1) * K) := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
        calc (2 * q) ^ (128 * b * (b + 1) * K)
            ≤ 2 ^ (128 * b * (b + 1) * K) * (p + 2) ^ (128 * b * (b + 1) * K) := h3
          _ ≤ 2 * (2 ^ (128 * b * (b + 1) * K) * (p + 2) ^ (128 * b * (b + 1) * K)) :=
            Nat.le_mul_of_pos_left _ two_pos
          _ = 2 * 2 ^ (128 * b * (b + 1) * K) * (p + 2) ^ (128 * b * (b + 1) * K) :=
            (mul_assoc _ _ _).symm
          _ ≤ 2 ^ p := this
      omega
    have hγK' : ((γ : ℝ) ^ K) ≤ (N : ℝ) := by exact_mod_cast hγK
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
    calc (γ : ℝ) = ((γ : ℝ) ^ K) ^ ((K : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
      _ ≤ (N : ℝ) ^ ((K : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hγK' (by positivity)
      _ ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN1' hKε
  · -- `|O|^{2K} ≤ N^{2K+2}`
    have hO := card_Ob q b h₀
    set C := (q + 1) ^ (h₀ * b)
    have hOK : (Fintype.card (Ob (Fin q) b h₀)) ^ (2 * K) ≤ N ^ (2 * K + 2) := by
      have e1 : (Fintype.card (Ob (Fin q) b h₀)) ^ (2 * K) ≤
          C ^ (2 * K) * 2 ^ ((b + 1) * (p + 1 + b)) := by
        refine (Nat.pow_le_pow_left hO _).trans ?_
        rw [mul_pow, ← pow_mul (2 : ℕ) ((b + 1) * q)]
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_)
        have : (b + 1) * q * (2 * K) = (b + 1) * (b * q) := by rw [← hbdef]; ring
        have hm' := Nat.div_mul_le_self (p + 1) b
        have hbq' : b * q ≤ p + 1 + b := by
          rw [hqdef, Nat.mul_add, mul_one, mul_comm]; omega
        rw [this]; exact Nat.mul_le_mul_left _ hbq'
      have e2 : C ^ (2 * K) * 2 ^ ((b + 2) + b * (b + 1)) ≤ 2 ^ (p + 1) := by
        have hM := hM₂ (p + 1) (by omega)
        have hC : C ^ (2 * K) ≤ (p + 1 + 2) ^ (h₀ * b * (2 * K)) := by
          show ((q + 1) ^ (h₀ * b)) ^ (2 * K) ≤ _
          rw [← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
        nlinarith [Nat.one_le_two_pow (n := (b + 2) + b * (b + 1))]
      have e3 : 2 ^ ((b + 1) * (p + 1 + b)) * 2 ^ (p + 1) =
          2 ^ (p * (2 * K + 2)) * 2 ^ ((b + 2) + b * (b + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; rw [hbdef]; ring
      have e4 : C ^ (2 * K) * 2 ^ ((b + 1) * (p + 1 + b)) ≤ 2 ^ (p * (2 * K + 2)) := by
        have hpos : 0 < 2 ^ ((b + 2) + b * (b + 1)) := by positivity
        refine Nat.le_of_mul_le_mul_right ?_ hpos
        calc C ^ (2 * K) * 2 ^ ((b + 1) * (p + 1 + b)) * 2 ^ ((b + 2) + b * (b + 1))
            = 2 ^ ((b + 1) * (p + 1 + b)) * (C ^ (2 * K) * 2 ^ ((b + 2) + b * (b + 1))) := by
              ring
          _ ≤ 2 ^ ((b + 1) * (p + 1 + b)) * 2 ^ (p + 1) := Nat.mul_le_mul_left _ e2
          _ = _ := e3
      calc _ ≤ _ := e1
        _ ≤ 2 ^ (p * (2 * K + 2)) := e4
        _ = (2 ^ p) ^ (2 * K + 2) := by rw [pow_mul]
        _ ≤ N ^ (2 * K + 2) := Nat.pow_le_pow_left hpN.le _
    have hOK' : ((Fintype.card (Ob (Fin q) b h₀) : ℝ)) ^ (2 * K) ≤ (N : ℝ) ^ (2 * K + 2) := by
      exact_mod_cast hOK
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
    have h2K : (2 * K : ℕ) ≠ 0 := by omega
    calc (Fintype.card (Ob (Fin q) b h₀) : ℝ)
        = (((Fintype.card (Ob (Fin q) b h₀) : ℝ)) ^ (2 * K)) ^ (((2 * K : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) h2K).symm
      _ ≤ ((N : ℝ) ^ (2 * K + 2)) ^ (((2 * K : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hOK' (by positivity)
      _ = (N : ℝ) ^ (1 + (K : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          have : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
          push_cast; field_simp
      _ ≤ (N : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
  · -- exposing
    have hr : Fintype.card (Fin q) ≤ 2 ^ Nat.clog 2 q := by
      rw [Fintype.card_fin]; exact Nat.le_pow_clog one_lt_two q
    have hex := short_exposing (σ := Fin q) (b := b) (h₀ := h₀) (Nat.clog 2 q) hb le_rfl hr
    have hB : Bmap (σ := Fin q) b h₀ = bil (fun o a a' => bcoef o (a, a')) := by
      funext x y o; rw [Bmap_eq_sum]; rfl
    rw [hB] at hex
    exact exposing_restrict (fun o a a' => bcoef (σ := Fin q) (b := b) (h₀ := h₀) o (a, a'))
      e e γ hex

end Kintali
