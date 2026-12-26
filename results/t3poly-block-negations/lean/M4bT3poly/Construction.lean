import M4bT3poly.Realize
import M4bT3poly.Bounds
import M4bT3poly.Cover

/-!
# The core construction (non-asymptotic form)

Compute the block-composed function
`x ↦ outer (fun v => blk v (x ∘ emb v))`
(`outer` a monotone circuit, `blk v` a general circuit computing a monotone function, the images of
the `emb v` pairwise disjoint) as follows, for a chosen band width `D ≥ 1`.

1. For each block `v` of positive length (at most `N` of them), split its weight range into bands
   `j = 0, …, T_v` of width `D` (`T_v = len v / D`) and build the monotone band circuits
   `b_{v,j}` (`M4bShim.band`, no NOT gates).
2. Build the thresholds `t_{v,j+1} = [w_v ≥ (j + 1) D]` (`j < T_v`, no NOT gates,
   `M4bShim.threshold`), `M = Σ_v T_v ≤ N / D` of them in total, and negate them all with a single
   inverter (`markovFischer_inverter M`). The only NOT gates of the whole circuit are the
   `Nat.clog 2 (M + 1)` NOT gates of this inverter.
3. Build `h_v = (∃ j < T_v, b_{v,j} ∧ ¬ t_{v,j+1}) ∨ b_{v,T_v}` (`bands_cover`) with AND and OR.
4. Blocks of length 0 are constant, so substitute constants into the corresponding inputs of the
   outer circuit (two shared constant gates). The outer monotone circuit becomes a De Morgan
   circuit with no NOT gates via `Monotone.toDeMorgan`.

The size is at most `coreBound N F B s outer.size` (`F` bounds `(len v + 1) ^ (D - 1)`, `B` bounds
the block lengths, `s` bounds the sizes of the block circuits).
-/

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MarkovFischer
  Cslib.BitString

namespace M4bT3poly

/-- Size bound for the constructed circuit (thresholds, inverter, bands and combination,
substitution, outer circuit, in this order). -/
def coreBound (N F B s S : ℕ) : ℕ :=
  N * (26 * B ^ 2 + 12 * B + 14) + (27 * N ^ 2 + 16 * N + 8) +
    (N * (2 * (F * (4 * s + 83 * B ^ 2 + 40 * B + 43)) + 4) + 2 + S)

/-- The lengths of embeddings with pairwise disjoint images sum to at most `N`. -/
theorem sum_len_le {N K : ℕ} (len : Fin K → ℕ) (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
    (hdisj : ∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w))) :
    ∑ v, len v ≤ N := by
  classical
  have hpd : (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun v => Finset.univ.map (emb v)) := by
    intro v _ w _ hvw
    have := hdisj v w hvw
    rw [Function.onFun, ← Finset.disjoint_coe]
    simpa using this
  calc ∑ v, len v = ∑ v, (Finset.univ.map (emb v)).card := by simp
    _ = (Finset.univ.biUnion fun v => Finset.univ.map (emb v)).card :=
        (Finset.card_biUnion hpd).symm
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
    _ = N := Finset.card_fin N

/-- Use the monotone band circuit through an input rewiring `e`. -/
theorem band_realizes {ℓ N' : ℕ} (c : Circuit Boolean.signature ℓ 1)
    (hc : Monotone fun x => c.eval Boolean.interpretation x 0) (a d : ℕ) (hb : a + d ≤ ℓ)
    (e : Fin ℓ → Fin N') :
    Realizes ((ℓ + 1) ^ d * (4 * c.size + 83 * ℓ ^ 2 + 40 * ℓ + 43)) 0
      (fun (z : BitString N') (_ : Fin 1) =>
        bandEval false true a (a + d + 1) (fun y => c.eval Boolean.interpretation y 0)
          (fun i => z (e i))) := by
  obtain ⟨C, hs, hn, he⟩ := M4bShim.band c hc a d hb
  have hW := W_le ℓ
  have h1 : Realizes ((ℓ + 1) ^ d * (4 * c.size + 83 * ℓ ^ 2 + 40 * ℓ + 43)) 0
      (fun (y : BitString ℓ) (_ : Fin 1) =>
        bandEval false true a (a + d + 1) (fun y => c.eval Boolean.interpretation y 0) y) := by
    refine ⟨C, hs.trans ?_, hn.le, fun y => funext fun j => ?_⟩
    · apply Nat.mul_le_mul_left
      omega
    · rw [Subsingleton.elim j 0]
      exact he y
  exact h1.mapIn e

/-- Use the threshold circuit `[t ≤ weight]` through an input rewiring `e`. -/
theorem thr_realizes {ℓ N' : ℕ} (t : ℕ) (e : Fin ℓ → Fin N') :
    Realizes (26 * ℓ ^ 2 + 12 * ℓ + 14) 0
      (fun (z : BitString N') (_ : Fin 1) => decide (t ≤ weight (fun i => z (e i)))) := by
  obtain ⟨C, hs, hn, he⟩ := M4bShim.threshold (n := ℓ) t
  have hW := W_le ℓ
  have h1 : Realizes (26 * ℓ ^ 2 + 12 * ℓ + 14) 0
      (fun (y : BitString ℓ) (_ : Fin 1) => decide (t ≤ weight y)) := by
    refine ⟨C, by omega, hn.le, fun y => funext fun j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact he y
  exact h1.mapIn e

/-- **Core construction** (non-asymptotic form). Given a band width `D ≥ 1`, a bound `B` on the
block lengths, `(len v + 1) ^ (D - 1) ≤ F`, and a bound `s` on the sizes of the block circuits,
the block-composed function is computed with size at most `coreBound N F B s outer.size` and at
most `Nat.clog 2 (N / D + 1)` NOT gates. -/
theorem core {N K : ℕ} (D : ℕ) (hD : 1 ≤ D) (len : Fin K → ℕ)
    (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
    (blk : (v : Fin K) → Circuit Boolean.signature (len v) 1)
    (outer : Circuit Monotone.signature K 1)
    (B s F : ℕ)
    (hlen : ∀ v, len v ≤ B)
    (hF : ∀ v, (len v + 1) ^ (D - 1) ≤ F)
    (hdisj : ∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w)))
    (hmono : ∀ v, Monotone fun y => (blk v).eval Boolean.interpretation y 0)
    (hs : ∀ v, (blk v).size ≤ s) :
    Realizes (coreBound N F B s outer.size) (Nat.clog 2 (N / D + 1))
      (fun x (_ : Fin 1) => outer.eval Monotone.interpretation
        (fun v => (blk v).eval Boolean.interpretation (fun i => x (emb v i)) 0) 0) := by
  classical
  -- enumerate the blocks of positive length
  obtain ⟨K', ⟨eV⟩⟩ : ∃ K', Nonempty ({v : Fin K // 0 < len v} ≃ Fin K') :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨bk, hbk⟩ : ∃ bk : Fin K' → Fin K, ∀ u, bk u = (eV.symm u).1 := ⟨_, fun _ => rfl⟩
  have hbk_pos : ∀ u, 0 < len (bk u) := fun u => by rw [hbk]; exact (eV.symm u).2
  have hbk_inj : Function.Injective bk := by
    intro u u' h
    rw [hbk, hbk] at h
    exact eV.symm.injective (Subtype.ext h)
  have hbk_eV : ∀ v (h : 0 < len v), bk (eV ⟨v, h⟩) = v := by
    intro v h; rw [hbk, Equiv.symm_apply_apply]
  have hsumN : ∑ u, len (bk u) ≤ N := by
    calc ∑ u, len (bk u) = ∑ v ∈ Finset.univ.image bk, len v :=
          (Finset.sum_image fun u _ u' _ h => hbk_inj h).symm
      _ ≤ ∑ v, len v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ N := sum_len_le len emb hdisj
  -- enumerate the thresholds to be negated (for block `bk u`, thresholds `j < len (bk u) / D`)
  obtain ⟨M, ⟨eT⟩⟩ : ∃ M, Nonempty ((Σ u : Fin K', Fin (len (bk u) / D)) ≃ Fin M) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  have hM : M ≤ N / D := by
    have hcard : M = ∑ u, len (bk u) / D := by
      rw [← Fintype.card_fin M, ← Fintype.card_congr eT, Fintype.card_sigma]
      simp
    rw [Nat.le_div_iff_mul_le (by omega), hcard, Finset.sum_mul]
    exact (Finset.sum_le_sum fun u _ => Nat.div_mul_le_self _ _).trans hsumN
  have hMN : M ≤ N := hM.trans (Nat.div_le_self N D)
  -- thresholds
  obtain ⟨thrF, hthrF⟩ : ∃ thrF : BitString N → BitString M, ∀ x i, thrF x i =
      decide ((((eT.symm i).2 : ℕ) + 1) * D ≤ weight (fun t => x (emb (bk (eT.symm i).1) t))) :=
    ⟨_, fun _ _ => rfl⟩
  have hThr : Realizes (M * (26 * B ^ 2 + 12 * B + 14)) 0 thrF := by
    have h := Realizes.pi (n := N) (m := M) (s := fun _ => 26 * B ^ 2 + 12 * B + 14)
      (k := fun _ => 0) (f := fun i x => thrF x i) (fun i => by
        have h1 := thr_realizes (N' := N) ((((eT.symm i).2 : ℕ) + 1) * D)
          (fun t => emb (bk (eT.symm i).1) t)
        refine (h1.mono ?_ le_rfl).congr fun x => ?_
        · have hl := hlen (bk (eT.symm i).1)
          have : len (bk (eT.symm i).1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hl 2
          omega
        · funext j; rw [hthrF])
    simpa using h
  -- inverter
  have hInv := (Realizes.inverter M).mono (inv_le M) le_rfl
  have hPre := (Realizes.wiring (n := N) (m := N) id).append (hThr.comp hInv)
  -- bands
  obtain ⟨FW, hFW⟩ : ∃ FW, FW = F * (4 * s + 83 * B ^ 2 + 40 * B + 43) := ⟨_, rfl⟩
  obtain ⟨bandF, hbandF⟩ : ∃ bandF : Fin K' → ℕ → BitString (N + M) → Bool, ∀ u j z,
      bandF u j z = bandEval false true (j * D) (j * D + bandWidth (len (bk u)) D j + 1)
        (fun y => (blk (bk u)).eval Boolean.interpretation y 0)
        (fun t => z (Fin.castAdd M (emb (bk u) t))) := ⟨_, fun _ _ _ => rfl⟩
  have hBand : ∀ u (j : ℕ), j ≤ len (bk u) / D →
      Realizes FW 0 (fun z (_ : Fin 1) => bandF u j z) := by
    intro u j hj
    have hjD : j * D ≤ len (bk u) :=
      (Nat.mul_le_mul_right D hj).trans (Nat.div_mul_le_self _ _)
    have hbw : j * D + bandWidth (len (bk u)) D j ≤ len (bk u) := by unfold bandWidth; omega
    have h1 := band_realizes (blk (bk u)) (hmono (bk u)) (j * D) (bandWidth (len (bk u)) D j) hbw
      (fun t => Fin.castAdd M (emb (bk u) t))
    refine (h1.mono ?_ le_rfl).congr fun z => ?_
    · have hbwD : bandWidth (len (bk u)) D j ≤ D - 1 := by unfold bandWidth; omega
      have hp : (len (bk u) + 1) ^ bandWidth (len (bk u)) D j ≤ F :=
        (Nat.pow_le_pow_right (by omega) hbwD).trans (hF (bk u))
      have hl := hlen (bk u)
      have hsz := hs (bk u)
      have hq : 4 * (blk (bk u)).size + 83 * len (bk u) ^ 2 + 40 * len (bk u) + 43 ≤
          4 * s + 83 * B ^ 2 + 40 * B + 43 := by
        have : len (bk u) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hl 2
        omega
      rw [hFW]
      exact Nat.mul_le_mul hp hq
    · funext j'; rw [hbandF]
  -- assembling h_v
  obtain ⟨H, hHdef⟩ : ∃ H : Fin K' → BitString (N + M) → Bool, ∀ u z, H u z =
      (decide (∃ j : Fin (len (bk u) / D),
          (bandF u j z && z (Fin.natAdd N (eT ⟨u, j⟩))) = true) ||
        bandF u (len (bk u) / D) z) := ⟨_, fun _ _ => rfl⟩
  have hH : ∀ u, Realizes (len (bk u) * (2 * FW + 4)) 0 (fun z (_ : Fin 1) => H u z) := by
    intro u
    have hterm : ∀ j : Fin (len (bk u) / D), Realizes (FW + 0 + 1) 0
        (fun z (_ : Fin 1) => bandF u j z && z (Fin.natAdd N (eT ⟨u, j⟩))) := fun j =>
      ((hBand u j j.2.le).and
        (Realizes.wiring (fun _ : Fin 1 => Fin.natAdd N (eT ⟨u, j⟩)))).mono le_rfl (by omega)
    have h1 := (Realizes.orFam hterm).or (hBand u (len (bk u) / D) le_rfl)
    refine (h1.mono ?_ (by omega)).congr fun z => ?_
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hT : len (bk u) / D ≤ len (bk u) := Nat.div_le_self _ _
      have hpos := hbk_pos u
      have h2 : (len (bk u) / D + 1) * FW ≤ (2 * len (bk u)) * FW :=
        Nat.mul_le_mul_right FW (by omega)
      nlinarith
    · funext j'; rw [hHdef]
  have hHs := Realizes.pi hH
  -- substitution (blocks of length 0 are constant) and the outer circuit
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin K → Fin K' ⊕ Bool, ∀ v, ρ v =
      if h : 0 < len v then Sum.inl (eV ⟨v, h⟩)
      else Sum.inr ((blk v).eval Boolean.interpretation (fun _ => false) 0) :=
    ⟨_, fun _ => rfl⟩
  have hAll := hPre.comp ((hHs.comp (Realizes.subst ρ)).comp (Realizes.ofMonotone outer))
  -- the value of h_v
  have hthrE : ∀ x u (j : Fin (len (bk u) / D)), thrF x (eT ⟨u, j⟩) =
      decide (((j : ℕ) + 1) * D ≤ weight (fun t => x (emb (bk u) t))) := by
    intro x u j
    have := hthrF x (eT ⟨u, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this
  have hHc : ∀ u x, H u (Fin.append (fun j => x (id j)) (fun i => !thrF x i)) =
      (blk (bk u)).eval Boolean.interpretation (fun t => x (emb (bk u) t)) 0 := by
    intro u x
    refine Eq.trans ?_ (bands_cover hD (fun y => (blk (bk u)).eval Boolean.interpretation y 0)
      (fun t => x (emb (bk u) t)))
    simp [hHdef, hbandF, hthrE]
  -- size, NOT count and value
  refine (hAll.mono ?_ ?_).congr ?_
  · have h1 : M * (26 * B ^ 2 + 12 * B + 14) ≤ N * (26 * B ^ 2 + 12 * B + 14) :=
      Nat.mul_le_mul_right _ hMN
    have h2 : 27 * M ^ 2 + 16 * M + 8 ≤ 27 * N ^ 2 + 16 * N + 8 := by
      have := Nat.pow_le_pow_left hMN 2; omega
    have h3 : ∑ u, len (bk u) * (2 * FW + 4) ≤ N * (2 * FW + 4) := by
      rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hsumN
    rw [coreBound, ← hFW]
    omega
  · simp only [Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    exact Nat.clog_mono_right 2 (by omega)
  · intro x
    funext j
    rw [Subsingleton.elim j 0]
    refine congrArg (fun f => outer.eval Monotone.interpretation f 0) (funext fun v => ?_)
    by_cases h : 0 < len v
    · simp only [hρ, h, ↓reduceDIte, Sum.elim_inl]
      rw [hHc, hbk_eV v h]
    · simp only [hρ, h, ↓reduceDIte, Sum.elim_inr, id]
      have : (fun _ : Fin (len v) => false) = (fun i => x (emb v i)) :=
        funext fun i => absurd i.2 (by omega)
      rw [this]

end M4bT3poly
