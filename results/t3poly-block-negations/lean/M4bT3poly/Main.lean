import M4bT3poly.Construction
import M4bT3poly.NotBound
import M4bT3poly.Asymptotic

/-!
# Main theorems (T3-poly: polylog block lengths, and general block lengths)

The statements are exactly those recorded in `Statement.lean` (checked there).

Take the band width `D = Nat.log (m + 1) N + 1` and build the circuit with `core`
(`Construction.lean`).

* NOT gates: at most `Nat.clog 2 (N / D + 1)`, which by `not_bound` (`NotBound.lean`) is at most
  the right-hand side of the statements for all `N ≥ 2` and `m ≥ 2`.
* Size: `(len v + 1) ^ (D - 1) ≤ (m + 1) ^ (D - 1) ≤ N`, so we may take `F = N`, and
  `coreBound ≤ 450 N ^ 2 · N ^ a · (B + 1) ^ 2` (`B` bounds the block lengths).
  In the polylog statement `B = m ≤ (log₂ N) ^ k`, and `450 (B + 1) ^ 2 ≤ N` for large `N`
  (`Asymptotic.lean`), giving at most `N ^ (a + 3)`. In the general statement `B = N` (by
  injectivity of the embeddings), and for `N ≥ 1800` the size is at most `N ^ (a + 5)`.
-/

open Filter Cslib Cslib.Circuits

namespace M4bT3poly

/-- A crude bound on `coreBound`. -/
theorem coreBound_le (N B X S : ℕ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hS : S ≤ X) :
    coreBound N N B X S ≤ 450 * (N ^ 2 * X * (B + 1) ^ 2) := by
  unfold coreBound
  have hQe : (B + 1) ^ 2 = B ^ 2 + 2 * B + 1 := by ring
  set Q := (B + 1) ^ 2 with hQ
  set Y := N ^ 2 * X * Q with hY
  have hQ1 : 1 ≤ Q := by omega
  have hXQ : 1 ≤ X * Q := by nlinarith
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hN2Y : N ^ 2 ≤ Y := by
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * (X * Q) := Nat.mul_le_mul_left _ hXQ
      _ = Y := by rw [hY]; ring
  have hNQY : N * Q ≤ Y := by
    calc N * Q ≤ N ^ 2 * Q := Nat.mul_le_mul_right _ hNN
      _ = N ^ 2 * 1 * Q := by ring
      _ ≤ N ^ 2 * X * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX)
  have hXY : X ≤ Y := by
    calc X = 1 * X * 1 := by ring
      _ ≤ N ^ 2 * X * Q := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by nlinarith)) hQ1
  -- each term
  have h1 : N * (26 * B ^ 2 + 12 * B + 14) ≤ 52 * Y := by
    have : 26 * B ^ 2 + 12 * B + 14 ≤ 52 * Q := by omega
    calc N * (26 * B ^ 2 + 12 * B + 14) ≤ N * (52 * Q) := Nat.mul_le_mul_left _ this
      _ = 52 * (N * Q) := by ring
      _ ≤ 52 * Y := Nat.mul_le_mul_left _ hNQY
  have h2 : 27 * N ^ 2 + 16 * N + 8 ≤ 51 * Y := by
    have : 1 ≤ N ^ 2 := by nlinarith
    omega
  have h3 : N * (2 * (N * (4 * X + 83 * B ^ 2 + 40 * B + 43)) + 4) ≤ 344 * Y := by
    have hA : 4 * X + 83 * B ^ 2 + 40 * B + 43 ≤ 170 * (X * Q) := by
      have hb : 83 * B ^ 2 + 40 * B + 43 ≤ 166 * Q := by omega
      have hQXQ : Q ≤ X * Q := by nlinarith
      have hXXQ : X ≤ X * Q := by nlinarith
      omega
    have hB : N * (4 * X + 83 * B ^ 2 + 40 * B + 43) ≤ 170 * (N * (X * Q)) := by
      calc N * (4 * X + 83 * B ^ 2 + 40 * B + 43) ≤ N * (170 * (X * Q)) :=
            Nat.mul_le_mul_left _ hA
        _ = 170 * (N * (X * Q)) := by ring
    have hNXQ : 1 ≤ N * (X * Q) := by nlinarith
    have hC : 2 * (N * (4 * X + 83 * B ^ 2 + 40 * B + 43)) + 4 ≤ 344 * (N * (X * Q)) := by
      omega
    calc N * (2 * (N * (4 * X + 83 * B ^ 2 + 40 * B + 43)) + 4) ≤ N * (344 * (N * (X * Q))) :=
          Nat.mul_le_mul_left _ hC
      _ = 344 * Y := by rw [hY]; ring
  omega

/-- The part shared by both statements: apply `core` with band width `D = Nat.log (m + 1) N + 1`
and return the size bound in the form `450 N ^ 2 N ^ a (B + 1) ^ 2`. -/
theorem main_step {N m K a : ℕ} (B : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) (len : Fin K → ℕ)
    (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
    (blk : (v : Fin K) → Circuit Boolean.signature (len v) 1)
    (outer : Circuit Circuits.Monotone.signature K 1)
    (hlenm : ∀ v, len v ≤ m) (hlenB : ∀ v, len v ≤ B)
    (hdisj : ∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w)))
    (hmono : ∀ v, _root_.Monotone fun y => (blk v).eval Boolean.interpretation y 0)
    (hbs : ∀ v, (blk v).size ≤ N ^ a) (hos : outer.size ≤ N ^ a) :
    ∃ C : Circuit Boolean.signature N 1,
      C.size ≤ 450 * (N ^ 2 * N ^ a * (B + 1) ^ 2) ∧
      (C.program.cost Boolean.notCost : ℝ) ≤
        Real.logb 2 N - Real.logb 2 (Real.logb 2 N) + Real.logb 2 (Real.logb 2 m) + 3 ∧
      ∀ x, C.eval Boolean.interpretation x 0 =
        outer.eval Circuits.Monotone.interpretation
          (fun v => (blk v).eval Boolean.interpretation (fun i => x (emb v i)) 0) 0 := by
  set D := Nat.log (m + 1) N + 1 with hD
  have hF : ∀ v, (len v + 1) ^ (D - 1) ≤ N := by
    intro v
    calc (len v + 1) ^ (D - 1) ≤ (m + 1) ^ (D - 1) :=
          Nat.pow_le_pow_left (by have := hlenm v; omega) _
      _ = (m + 1) ^ Nat.log (m + 1) N := by rw [hD, Nat.add_sub_cancel]
      _ ≤ N := Nat.pow_log_le_self (m + 1) (by omega)
  obtain ⟨C, hCs, hCk, hCe⟩ := core D (by omega) len emb blk outer B (N ^ a) N hlenB hF hdisj
    hmono hbs
  refine ⟨C, ?_, ?_, fun x => congrFun (hCe x) 0⟩
  · exact hCs.trans (coreBound_le N B (N ^ a) outer.size (by omega)
      (Nat.one_le_pow _ _ (by omega)) hos)
  · have hk : (C.program.cost Boolean.notCost : ℝ) ≤ (Nat.clog 2 (N / D + 1) : ℝ) := by
      exact_mod_cast hCk
    exact hk.trans (not_bound N m hN hm)

/-- Statement 1 (block lengths at most polylogarithmic). -/
theorem t3poly_polylog :
  ∀ (a A k : ℕ), a + 3 ≤ A →
    ∀ᶠ N in atTop, ∀ (m K : ℕ) (len : Fin K → ℕ) (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
      (blk : (v : Fin K) → Circuit Boolean.signature (len v) 1)
      (outer : Circuit Circuits.Monotone.signature K 1),
      2 ≤ m → m ≤ (Nat.log 2 N) ^ k →
      (∀ v, len v ≤ m) →
      (∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w))) →
      (∀ v, _root_.Monotone fun y => (blk v).eval Boolean.interpretation y 0) →
      (∀ v, (blk v).size ≤ N ^ a) →
      outer.size ≤ N ^ a →
      ∃ C : Circuit Boolean.signature N 1,
        C.size ≤ N ^ A ∧
        (C.program.cost Boolean.notCost : ℝ) ≤
          Real.logb 2 N - Real.logb 2 (Real.logb 2 N) + Real.logb 2 (Real.logb 2 m) + 3 ∧
        ∀ x, C.eval Boolean.interpretation x 0 =
          outer.eval Circuits.Monotone.interpretation
            (fun v => (blk v).eval Boolean.interpretation (fun i => x (emb v i)) 0) 0 := by
  intro a A k hA
  filter_upwards [eventually_polylog_le k 450, eventually_ge_atTop 2] with N hNk hN
  intro m K len emb blk outer hm hmk hlen hdisj hmono hbs hos
  obtain ⟨C, hCs, hCk, hCe⟩ := main_step m hN hm len emb blk outer hlen hlen hdisj hmono hbs hos
  refine ⟨C, hCs.trans ?_, hCk, hCe⟩
  have hm1 : (m + 1) ^ 2 ≤ ((Nat.log 2 N) ^ k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h450 : 450 * (m + 1) ^ 2 ≤ N := (Nat.mul_le_mul_left 450 hm1).trans hNk
  calc 450 * (N ^ 2 * N ^ a * (m + 1) ^ 2) = N ^ 2 * N ^ a * (450 * (m + 1) ^ 2) := by ring
    _ ≤ N ^ 2 * N ^ a * N := Nat.mul_le_mul_left _ h450
    _ = N ^ (a + 3) := by ring
    _ ≤ N ^ A := Nat.pow_le_pow_right (by omega) hA

/-- Statement 2 (general block lengths). -/
theorem t3poly_general :
  ∀ (a A : ℕ), a + 5 ≤ A →
    ∀ᶠ N in atTop, ∀ (m K : ℕ) (len : Fin K → ℕ) (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
      (blk : (v : Fin K) → Circuit Boolean.signature (len v) 1)
      (outer : Circuit Circuits.Monotone.signature K 1),
      2 ≤ m →
      (∀ v, len v ≤ m) →
      (∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w))) →
      (∀ v, _root_.Monotone fun y => (blk v).eval Boolean.interpretation y 0) →
      (∀ v, (blk v).size ≤ N ^ a) →
      outer.size ≤ N ^ a →
      ∃ C : Circuit Boolean.signature N 1,
        C.size ≤ N ^ A ∧
        (C.program.cost Boolean.notCost : ℝ) ≤
          Real.logb 2 N - Real.logb 2 (Real.logb 2 N) + Real.logb 2 (Real.logb 2 m) + 3 ∧
        ∀ x, C.eval Boolean.interpretation x 0 =
          outer.eval Circuits.Monotone.interpretation
            (fun v => (blk v).eval Boolean.interpretation (fun i => x (emb v i)) 0) 0 := by
  intro a A hA
  filter_upwards [eventually_ge_atTop 1800] with N hN
  intro m K len emb blk outer hm hlen hdisj hmono hbs hos
  have hlenN : ∀ v, len v ≤ N := fun v => by
    simpa using Fintype.card_le_of_embedding (emb v)
  obtain ⟨C, hCs, hCk, hCe⟩ :=
    main_step N (by omega) hm len emb blk outer hlen hlenN hdisj hmono hbs hos
  refine ⟨C, hCs.trans ?_, hCk, hCe⟩
  have hN1 : (N + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
  have h1800 : 450 * (N + 1) ^ 2 ≤ N ^ 2 * N := by
    calc 450 * (N + 1) ^ 2 ≤ 450 * (4 * N ^ 2) := Nat.mul_le_mul_left _ hN1
      _ = N ^ 2 * 1800 := by ring
      _ ≤ N ^ 2 * N := Nat.mul_le_mul_left _ hN
  calc 450 * (N ^ 2 * N ^ a * (N + 1) ^ 2) = N ^ 2 * N ^ a * (450 * (N + 1) ^ 2) := by ring
    _ ≤ N ^ 2 * N ^ a * (N ^ 2 * N) := Nat.mul_le_mul_left _ h1800
    _ = N ^ (a + 5) := by ring
    _ ≤ N ^ A := Nat.pow_le_pow_right (by omega) hA

end M4bT3poly
