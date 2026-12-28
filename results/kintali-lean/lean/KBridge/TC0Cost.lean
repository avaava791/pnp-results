import KBridge.TC0
import KBridge.LevelStep

/-!
# The protocol for `TC⁰` (Kintali, Section 6)

Every circuit of constant depth `H` over unbounded fan-in AND, OR and majority, with fan-in at
most `(n+1)^A`, has the communication cost bound of Lemma A: converted by `TC0.toFormula` it is
a formula of depth `O(H · A · log n)`, i.e. `2^depth ≤ n^a` for a constant `a`.
-/

noncomputable section
namespace KBridge.TC0
open Finset NC1 NC1.Level

theorem pow_clog_le {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self one_lt_two h
    have h0 : 0 < Nat.clog 2 x := Nat.clog_pos one_lt_two h
    calc 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
          rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h0).symm
      _ ≤ 2 * x := by omega
  · have : x = 1 := by omega
    subst this; simp

theorem two_pow_cost_le (F : ℕ) : 2 ^ cost F ≤ 2 ^ 15 * (F + 1) ^ 10 := by
  have h1 : 2 ^ Nat.clog 2 F ≤ 2 * (F + 1) := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp
    · exact (pow_clog_le h).trans (by omega)
  have h2 : 2 ^ Nat.clog 2 (F + 1) ≤ 2 * (F + 1) := pow_clog_le (by omega)
  have e : 2 ^ cost F =
      (2 ^ Nat.clog 2 F) ^ 6 * (2 ^ Nat.clog 2 (F + 1)) ^ 4 * 2 ^ 5 := by
    simp only [cost, width, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e]
  calc (2 ^ Nat.clog 2 F) ^ 6 * (2 ^ Nat.clog 2 (F + 1)) ^ 4 * 2 ^ 5
      ≤ (2 * (F + 1)) ^ 6 * (2 * (F + 1)) ^ 4 * 2 ^ 5 := by gcongr
    _ = 2 ^ 15 * (F + 1) ^ 10 := by ring

/-- **The `TC⁰` protocol**: for each depth `H` and fan-in exponent `A` there is `n₀` such that for
`n ≥ n₀`, every circuit of depth at most `H` and fan-in at most `(n+1)^A` computes a function with
the cost bound of Lemma A. -/
theorem tc0_hasCost (H A : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ I : Blocks n (2 ^ (Nat.log 2 n / 32)),
    ∀ t : TC n, t.depth ≤ H → t.fanin ≤ (n + 1) ^ A → HasCost I t.eval (Nat.sqrt n) := by
  set a := H * (20 * A + 35) + 1
  obtain ⟨n₀, hn₀⟩ := KBridge.Step.lemmaA a (by omega)
  refine ⟨max n₀ 2, fun n hn I t hH hF => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨φ, he, hd⟩ := toFormula ((n + 1) ^ A) t hF
  have heq : t.eval = φ.eval := funext fun x => (he x).symm
  rw [heq]
  refine hn₀ n (le_trans (le_max_left _ _) hn) I φ ?_
  set F := (n + 1) ^ A
  have hF1 : F + 1 ≤ n ^ (2 * A + 2) := by
    have h1 : n + 1 ≤ n ^ 2 := by nlinarith
    calc F + 1 ≤ (n + 1) ^ A * (n + 1) := by
          have : 1 ≤ (n + 1) ^ A := Nat.one_le_pow _ _ (by omega)
          simp only [F]; nlinarith
      _ = (n + 1) ^ (A + 1) := by ring
      _ ≤ (n ^ 2) ^ (A + 1) := Nat.pow_le_pow_left h1 _
      _ = n ^ (2 * A + 2) := by rw [← pow_mul]; ring_nf
  have hc : 2 ^ cost F ≤ n ^ (20 * A + 35) := by
    calc 2 ^ cost F ≤ 2 ^ 15 * (F + 1) ^ 10 := two_pow_cost_le F
      _ ≤ n ^ 15 * (n ^ (2 * A + 2)) ^ 10 := by
          gcongr
      _ = n ^ (20 * A + 35) := by rw [← pow_mul, ← pow_add]; ring_nf
  calc 2 ^ φ.depth ≤ 2 ^ (H * cost F) :=
        Nat.pow_le_pow_right (by omega) (hd.trans (Nat.mul_le_mul_right _ hH))
    _ = (2 ^ cost F) ^ H := by rw [mul_comm, pow_mul]
    _ ≤ (n ^ (20 * A + 35)) ^ H := Nat.pow_le_pow_left hc _
    _ ≤ n ^ a := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by simp only [a]; nlinarith)

end KBridge.TC0
