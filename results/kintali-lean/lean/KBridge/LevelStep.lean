import KBridge
import KBridge.StepLabels
import KBridge.StepSecond
import KBridge.StepKey
import KBridge.StepMisc
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The inductive step of Proposition 7.1 (Kintali §3.3) in Fortnow's development

`NC1.Level.LevelStep` is stated but not proved in Fortnow's `NC1Level.lean`; its ingredients
are. This file assembles them with concrete labels (`StepLabels`, `StepSecond`, `StepKey`).
-/

noncomputable section
namespace KBridge.Step
open Finset NC1 NC1.Level

/-- A finite field with `2^k` elements. -/
theorem exists_field (k : ℕ) (hk : k ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K), Fintype.card K = 2 ^ k := by
  classical
  let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  refine ⟨GaloisField 2 k, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 k hk

/-- `3 C ≤ n^{ε/3}` for large `n`. -/
theorem eventually_big (C ε : ℝ) (hε : 0 < ε) : ∃ n₃ : ℕ, ∀ n ≥ n₃, 3 * C ≤ (n : ℝ) ^ (ε / 3) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (3 * C) 1) ^ (3 / ε))
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (max (3 * C) 1) ^ (3 / ε) ≤ (n : ℝ) := le_trans hN.le (by exact_mod_cast hn)
  have h0 : (0 : ℝ) ≤ (max (3 * C) 1) ^ (3 / ε) := by positivity
  calc 3 * C ≤ max (3 * C) 1 := le_max_left _ _
    _ = ((max (3 * C) 1) ^ (3 / ε)) ^ (ε / 3) := by
        rw [← Real.rpow_mul (by positivity)]
        rw [show 3 / ε * (ε / 3) = 1 by field_simp, Real.rpow_one]
    _ ≤ (n : ℝ) ^ (ε / 3) := Real.rpow_le_rpow h0 h1 (by positivity)

theorem levelStep : LevelStep := by
  intro H l ih δ ε Δ hδ hε hΔ
  classical
  -- the constants (lines 948-954)
  set δ₀ : ℝ := min δ (ε / 6) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min hδ (by positivity)
  obtain ⟨e, t, d, he, ht, hpar⟩ := Cost.parameters H δ₀ ε hδ₀pos hε
  set R : ℕ := 2 ^ e with hRdef
  have hR2 : 2 ≤ R := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) he
    simpa [hRdef] using this
  set κ : ℕ := R ^ 2 + R - 1 with hκdef
  set J : ℕ := R * (R - 1) + 1 with hJdef
  have hJpos : 0 < J := by omega
  have hκcast : (κ : ℝ) = (R : ℝ) ^ 2 + R - 1 := by
    rw [hκdef, Nat.cast_sub (by nlinarith)]; push_cast; ring
  obtain ⟨hlab, hplay, r1, r2, r3⟩ := hpar (R : ℝ) ((R : ℝ) ^ 2 + R - 1) (1 / t) d
    (by rw [hRdef]; push_cast; ring) rfl rfl rfl
  rw [← hκcast] at hlab hplay r3
  -- Lemma 6.1 (the matching identity)
  obtain ⟨G, move, ι, instι, M, hM, hG⟩ :=
    Isolate.exists_G_expanded (α := Fin κ) e (by simp [hκdef, hRdef])
  -- thresholds of the recursive calls and of the projected families
  obtain ⟨n₁, hrec⟩ := recursive_call ih (1 / (2 * t)) (ε / 3) (Δ * (J * (R - 1)))
    (by positivity) (by positivity)
    (Nat.mul_pos (by omega) (Nat.mul_pos hJpos (by omega)))
  obtain ⟨n₂, hfam⟩ := family_shared splitLemma H (1 / (2 * (t * J))) (ε / 6) (R * (d - 1))
    (by positivity) (by positivity)
  set C : ℝ := (κ.choose R : ℝ) + Fintype.card ι + J with hCdef
  obtain ⟨n₃, hn₃⟩ := eventually_big C ε hε
  refine ⟨max (max n₁ n₂) (max n₃ (2 ^ (t * (H + J + 1)))),
    fun n hn T P _ view big miss hl => ?_⟩
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn₃' : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₄ : 2 ^ (t * (H + J + 1)) ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := t * (H + J + 1)); omega
  have hlog : t * (H + J + 1) ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn₄
  set k := Nat.log 2 n / t with hkdef
  have hk : H + J + 1 ≤ k := (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact hlog)
  obtain ⟨K, _, _, _, hKcard⟩ := exists_field k (by omega)
  let m := 2 ^ (Nat.log 2 n / 8)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hm : m ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 hn0)
  -- the players `(c, f)` (lines 958-962): at most `n^δ` of them, so a subfamily of `P`
  have hcardPL : Fintype.card (PL K κ R) = (2 ^ k) ^ (1 + κ * R ^ 2) := by
    simp only [PL, C2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hKcard]
    ring
  have hPLle : (Fintype.card (PL K κ R) : ℝ) ≤ Fintype.card P := by
    have h1 := Cost.players_few n t κ R δ₀ hn0 ht (by
      have : ((1 + κ * R ^ 2 : ℕ) : ℝ) / t = 1 / t * (1 + κ * R ^ 2) := by push_cast; ring
      rw [this]; exact hplay)
    rw [hcardPL]
    refine le_trans h1 (le_trans ?_ big)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left _ _)
  obtain ⟨lab⟩ : Nonempty (PL K κ R ↪ P) :=
    Function.Embedding.nonempty_of_card_le (by exact_mod_cast hPLle)
  set view' : PL K κ R → Finset (Fin n) := fun p => view (lab p) with hview'
  have miss' : ∀ j, (univ.filter fun p => j ∉ view' p).card ≤ Δ := by
    intro j
    refine le_trans ?_ (miss j)
    rw [← card_map lab]
    refine card_le_card fun p hp => ?_
    obtain ⟨p', hp', rfl⟩ := mem_map.mp hp
    simpa [view'] using hp'
  -- the labels of the gates (lines 955-957)
  letI := T.fin (l + 1)
  letI := T.fin l
  have hIcard : Fintype.card (T.Gate (l + 1)) ≤ Fintype.card (Fin κ → C3 K d R) := by
    refine (T.size (l + 1) hl).trans ?_
    have h2 := Cost.labels_enough n t H κ d R ht (by
      have h3 : ((H : ℝ) + 1) * t ≤ κ * d * R ^ 2 := by
        rw [show 1 / (t : ℝ) * κ * d * R ^ 2 = κ * d * R ^ 2 / t by ring] at hlab
        exact (le_div_iff₀ (by exact_mod_cast ht)).mp hlab
      exact_mod_cast h3) (by omega)
    refine h2.trans (le_of_eq ?_)
    simp only [C3, Fintype.card_fun, Fintype.card_fin, hKcard]
    ring
  obtain ⟨ζe⟩ := Function.Embedding.nonempty_of_card_le hIcard
  set ζ : T.Gate (l + 1) → Fin κ → C3 K d R := fun i => ζe i with hζ
  have ζinj : Function.Injective ζ := ζe.injective
  -- the points `𝒵` and the surjection `θ` (lines 962, 1027)
  have hJq : J ≤ Fintype.card K := by
    rw [hKcard]
    exact le_trans (by omega) (Nat.lt_two_pow_self (n := k)).le
  obtain ⟨zβ⟩ : Nonempty (Fin J ↪ K) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hJq)
  set Z : Finset K := univ.map zβ with hZdef
  have hZcard : Z.card = J := by simp [hZdef]
  have hZne : Z.Nonempty := ⟨zβ ⟨0, hJpos⟩, mem_map_of_mem _ (mem_univ _)⟩
  have hzβZ : ∀ β, zβ β ∈ Z := fun β => mem_map_of_mem _ (mem_univ _)
  set u := 2 ^ (Nat.log 2 n / (t * J)) with hudef
  obtain ⟨hu1, hu2⟩ := Cost.u_bounds n t J ht hJpos (le_trans (by nlinarith) hlog)
  obtain ⟨θ, onto⟩ := exists_theta (K := K) (Zi := Fin J) u (by positivity)
    (by rw [Fintype.card_fin, hKcard]; exact hu1)
  have hqbig : (n : ℝ) ^ ((1 : ℝ) / (2 * t)) ≤ Fintype.card K := by
    rw [hKcard]
    exact Cost.teams_many_real n t ht (le_trans (Nat.le_mul_of_pos_right t (by omega)) hlog)
  ------------------------------------------------------------------------------------------
  -- Stage 1: the recursive calls, one for each slot `S` and restriction `s` (lines 964-985)
  ------------------------------------------------------------------------------------------
  let S1 : Finset (Finset (Fin κ) × (Fin κ → C3 K d R)) :=
    univ.filter fun As => As.1.card = R ∧ ∀ j ∉ As.1, As.2 j = 0
  let Good1 : Finset (Fin κ) × (Fin κ → C3 K d R) → List (Fn n) → Prop := fun As Ψ =>
    ∀ g : T.Gate l, ∃ σ : K → Fn n,
      (∀ b, Sees (teamView view' (U Z As.1 As.2 b)) Ψ (σ b)) ∧ ∀ z, T.val l g z = ∑ b, σ b z
  set c₁ : ℕ := ⌊(m : ℝ) * (n : ℝ) ^ (ε / 3)⌋₊ with hc₁
  obtain ⟨Ψ1, pub1, len1, good1⟩ := sequential view' S1 c₁ Good1 []
    (fun As Ψ Ψ' h g => by
      obtain ⟨σ, hs, tot⟩ := h g
      exact ⟨σ, fun b => (hs b).mono subset_rfl fun ψ hψ => List.mem_append_right _ hψ, tot⟩)
    (fun As hAs Ψ₁ => by
      have hA : As.1.Nonempty := by
        have := (mem_filter.mp hAs).2.1
        exact card_pos.mp (by omega)
      obtain ⟨Ψ, pub, len, sh⟩ := hrec n hn₁ T (PL K κ R) K view' (fun b => U Z As.1 As.2 b)
        (Ψ₁ ++ []) (fun b => U_nonempty hR2 hZne hA As.2 b) hqbig
        (fun j => by
          have := U_missed hR2 view' Z As.1 As.2 Δ miss' j
          rwa [hZcard] at this) (by omega)
      exact ⟨Ψ, pub, Nat.le_floor len, sh⟩)
  choose! σ1 hσ1 htot1 using good1
  let restr : Finset (Fin κ) → (Fin κ → C3 K d R) → Fin κ → C3 K d R :=
    fun A s j => if j ∈ A then s j else 0
  have restr_mem : ∀ A s, A.card = R → (A, restr A s) ∈ S1 := by
    intro A s hA
    refine mem_filter.mpr ⟨mem_univ _, hA, fun j hj => ?_⟩
    show (if j ∈ A then s j else 0) = 0
    rw [if_neg hj]
  -- the shares `σ_{S,b}(ζ', e)` of the arguments
  let σ : Fin m → T.Gate (l + 1) → Finset (Fin κ) → K → Fn n :=
    fun e i A b => σ1 (A, restr A (ζ i)) (T.arg l i e) b
  have share : ∀ e i k, ∀ A ∈ M k, ∀ z, ∑ b, σ e i A b z = T.args l i e z := by
    intro e i k A hA z
    exact (htot1 _ (restr_mem A (ζ i) ((hM k).2.1 A hA)) (T.arg l i e) z).symm
  have hσseen : ∀ e i A, A.card = R → ∀ b,
      Sees (teamView view' (U Z A (restr A (ζ i)) b)) Ψ1 (σ e i A b) := by
    intro e i A hA b
    have := hσ1 _ (restr_mem A (ζ i) hA) (T.arg l i e) b
    simpa only [List.append_nil] using this
  have restr_eq : ∀ A (s : Fin κ → C3 K d R), ∀ j ∈ A, restr A s j = s j := by
    intro A s j hj
    show (if j ∈ A then s j else 0) = s j
    rw [if_pos hj]
  ------------------------------------------------------------------------------------------
  -- Stage 3: the second sum, shared by projected teams (lines 1020-1048)
  ------------------------------------------------------------------------------------------
  let proj' : C3 K d R → K → (Fin d → Fin R → K) := fun s b => proj s b
  let asg : (k : ι) → T.Gate (l + 1) → T.Gate (l + 1) → Fin J := fun k i t =>
    if h : ∃ β : Fin J, ∀ A ∈ M k, Differs A (fun j => projZ (ζ t j) (zβ β)) (ζ i) (zβ β)
    then h.choose else ⟨0, hJpos⟩
  let fam : Fin J → (Fin κ → Fin d → Fin R → K) → Finset (T.Gate (l + 1)) := fun β sb =>
    univ.filter fun t => (fun j => projZ (ζ t j) (zβ β)) = sb
  let missF : Fin J → (Fin κ → Fin d → Fin R → K) → (k : ι) → ({A // A ∈ M k} → K) →
      T.Gate (l + 1) → Finset (Fin u) := fun β sb k _ i =>
    if hg : ∀ A ∈ M k, Differs A sb (ζ i) (zβ β) then
      (projected_bad (by omega) θ zβ β Z (hzβZ β) sb (ζ i) (M k) hg).choose
    else ∅
  let Good3 : Fin J × (Fin κ → Fin d → Fin R → K) → List (Fn n) → Prop := fun βs Ψ =>
    ∀ t ∈ fam βs.1 βs.2, ∀ y : Fin m → Bit, ∃ h : Fin u → Fn n,
      (∀ l', Sees (teamView view' (V θ zβ βs.1 βs.2 l')) Ψ (h l')) ∧
      ∀ z, ∑ l', h l' z =
        if (fun e => Isolate.secondPart ζ proj' M asg (fun i A b => σ e i A b z) t βs.1) = y
        then 1 else 0
  set c₃ : ℕ := ⌊(m : ℝ) * (n : ℝ) ^ (ε / 6)⌋₊ with hc₃
  have hU : (n : ℝ) ^ (1 / (2 * ((t : ℝ) * J))) ≤ Fintype.card (Fin u) := by
    rw [Fintype.card_fin]
    have := Cost.rpow_le_of_le_pow u n 1 (2 * (t * J)) (by positivity) (by simpa using hu2)
    simpa using this
  obtain ⟨Ψ3, pub3, len3, good3⟩ := sequential view' (univ : Finset (Fin J × _)) c₃ Good3 Ψ1
    (fun βs Ψ Ψ' h t ht y => by
      obtain ⟨hh, hs, tot⟩ := h t ht y
      exact ⟨hh, fun l' => (hs l').mono subset_rfl fun ψ hψ => List.mem_append_right _ hψ, tot⟩)
    (fun βs _ Ψ₁ => by
      obtain ⟨Ψ', pub, len, sh⟩ := hfam n hn₂ m (PL K κ R) (Fin κ) (T.Gate (l + 1)) K
        (C3 K d R) (Fin d → Fin R → K) ι (Fin J) (Fin u) view' (Ψ₁ ++ Ψ1) ζ proj' M asg σ βs.1
        (V θ zβ βs.1 βs.2) (fam βs.1 βs.2) (missF βs.1 βs.2) hU
        (fun k b i => by
          simp only [missF]
          split
          · rename_i hg
            exact (projected_bad (by omega) θ zβ βs.1 Z (hzβZ βs.1) βs.2 (ζ i) (M k) hg).choose_spec.1.trans
              (by rw [(hM k).1])
          · simp)
        (fun e k b i occ l' hl' => by
          obtain ⟨t, ht, hi⟩ := occ
          simp only [Isolate.secondSet, mem_filter, mem_univ, true_and] at hi
          obtain ⟨⟨_, hslots⟩, hasg⟩ := hi
          have htf : (fun j => projZ (ζ t j) (zβ βs.1)) = βs.2 := by
            simpa [fam] using ht
          -- the occurrence differs from the target in every slot, so `asg` picked a good point
          have hdiff : ∀ A ∈ M k, ¬ ∀ j ∈ A, ζ i j = ζ t j := fun A hA => (hslots ⟨A, hA⟩).2
          obtain ⟨β', hβ'Z, hβ'⟩ := exists_good_beta (by omega) Z (M k)
            (by rw [hZcard]) (hM k).1 (ζ t) (ζ i) hdiff
          obtain ⟨b0, -, rfl⟩ := mem_map.mp hβ'Z
          have hex : ∃ β : Fin J, ∀ A ∈ M k,
              Differs A (fun j => projZ (ζ t j) (zβ β)) (ζ i) (zβ β) := ⟨b0, hβ'⟩
          have hgoodβ : ∀ A ∈ M k, Differs A βs.2 (ζ i) (zβ βs.1) := by
            have := hex.choose_spec
            have e1 : hex.choose = βs.1 := by
              have := hasg; simp only [asg, dif_pos hex] at this; exact this
            rw [e1, htf] at this
            exact this
          simp only [missF, dif_pos hgoodβ] at hl'
          let b' : Finset (Fin κ) → K := fun S => if h : S ∈ M k then b ⟨S, h⟩ else 0
          have sub := (projected_bad (by omega) θ zβ βs.1 Z (hzβZ βs.1) βs.2 (ζ i) (M k)
            hgoodβ).choose_spec.2 b' (fun S => restr S (ζ i)) (fun S _ j hj => restr_eq S _ j hj)
            (fun S hS j hj c => by
              rw [← htf, ← sS_eq_pYX]
              refine eval_sS_eq ?_ c (zβ βs.1)
              have := (hslots ⟨S, hS⟩).1 j hj
              simpa [b', dif_pos hS] using this) l' hl'
          have hsee := team_sees_product view' (V θ zβ βs.1 βs.2 l') (M k)
            (fun S => U Z S (restr S (ζ i)) (b' S)) sub (Ψ₁ ++ Ψ1)
            (fun S => σ e i S (b' S))
            (fun S hS => (hσseen e i S ((hM k).2.1 S hS) (b' S)).mono subset_rfl
              fun ψ hψ => List.mem_append_right _ hψ)
          have e2 : (fun z => ∏ S ∈ M k, σ e i S (b' S) z) =
              fun z => ∏ A : {A // A ∈ M k}, σ e i A.1 (b A) z := by
            funext z
            rw [← Finset.prod_coe_sort (M k)]
            refine Finset.prod_congr rfl fun A _ => ?_
            simp [b', dif_pos A.2]
          rw [e2] at hsee
          exact hsee)
        ((card_filter_le _ _).trans (by rw [card_univ]; exact T.size (l + 1) hl)) hm
      exact ⟨Ψ', PublishedFrom.ofTeams view' _ (fun l' => V_nonempty (by omega) θ onto zβ _ _ l') pub,
        Nat.le_floor len, sh⟩)
  choose! hh hhseen hhsplit using good3
  ------------------------------------------------------------------------------------------
  -- Assembly: the keyed broadcast and the shares of the gate outputs (`level_step`)
  ------------------------------------------------------------------------------------------
  obtain ⟨key, hkey⟩ := key_exists M (fun k => (hM k).2.2) (R - 1) (R * R)
    (fun k => card_compl (M k) R (by simp [hκdef]) (hM k).1 (hM k).2.1 (hM k).2.2)
    (fun k => card_union (M k) R (hM k).1 (hM k).2.1 (hM k).2.2) ζ proj'
  have pubΨ : Published view' (Ψ3 ++ Ψ1) := by
    have p1 : Published view' Ψ1 := by
      simpa only [List.append_nil] using pub1.published Published.nil
    exact pub3.published p1
  have seenBy : ∀ e k (b : {A // A ∈ M k} → K) i, ∃ p,
      Sees (view' p) (Ψ3 ++ Ψ1) (fun z => ∏ A : {A // A ∈ M k}, σ e i A.1 (b A) z) := by
    intro e k b i
    let b' : Finset (Fin κ) → K := fun S => if h : S ∈ M k then b ⟨S, h⟩ else 0
    obtain ⟨p, hp⟩ := seen_product hR2 view' Z hZne (M k) (hM k).2.2
      (fun S hS => card_pos.mp (by rw [(hM k).2.1 S hS]; omega)) (ζ i) b'
      (fun S => restr S (ζ i)) (fun S _ j hj => restr_eq S _ j hj) (Ψ3 ++ Ψ1)
      (fun S => σ e i S (b' S))
      (fun S hS => (hσseen e i S ((hM k).2.1 S hS) (b' S)).mono subset_rfl
        fun ψ hψ => List.mem_append_right _ hψ)
    refine ⟨p, ?_⟩
    have e2 : (fun z => ∏ S ∈ M k, σ e i S (b' S) z) =
        fun z => ∏ A : {A // A ∈ M k}, σ e i A.1 (b A) z := by
      funext z
      rw [← Finset.prod_coe_sort (M k)]
      refine Finset.prod_congr rfl fun A _ => ?_
      simp [b', dif_pos A.2]
    rwa [e2] at hp
  obtain ⟨L, lenL, pubL, shL⟩ := level_step view' pubΨ (fun i e => T.args l i e) ζ ζinj proj'
    G move M hG σ (fun e i k A hA z => share e i k A hA z) key hkey seenBy asg θ onto
    (fun t c => named (ζ t) c) (fun t β y => hh (β, fun j => projZ (ζ t j) (zβ β)) t y)
    (fun t z β y => hhsplit _ (mem_univ _) t (by simp [fam]) y z)
    (fun t c β y => (hhseen _ (mem_univ _) t (by simp [fam]) y (θ c β)).mono
      (teamView_subset view' (named_mem_V θ zβ β (ζ t) c)) fun _ h => h)
  refine ⟨L ++ (Ψ3 ++ Ψ1), published_of_sub lab view pubL, ?_,
    fun g => shared_of_sub lab view (shL g (T.fn (l + 1) g))⟩
  ------------------------------------------------------------------------------------------
  -- Cost of the induction (lines 1066-1086)
  ------------------------------------------------------------------------------------------
  have qpow : ∀ x : ℕ, 3 * ((1 : ℝ) / t * x) < ε →
      (((2 ^ k) ^ x : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 3) := by
    intro x hx
    have h1 := Cost.le_rpow_of_pow_le ((2 ^ k) ^ x) n x t ht (Cost.count_le n t x hn0)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
    have : (x : ℝ) / t = 1 / t * x := by ring
    linarith
  have hC1 : (κ.choose R : ℝ) ≤ C := by
    rw [hCdef]; have := Nat.cast_nonneg (α := ℝ) (Fintype.card ι); have := Nat.cast_nonneg (α := ℝ) J
    linarith
  have hC2 : (Fintype.card ι : ℝ) ≤ C := by
    rw [hCdef]; have := Nat.cast_nonneg (α := ℝ) (κ.choose R); have := Nat.cast_nonneg (α := ℝ) J
    linarith
  have hC3 : (J : ℝ) ≤ C := by
    rw [hCdef]; have := Nat.cast_nonneg (α := ℝ) (κ.choose R)
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card ι); linarith
  have hCpos : 0 ≤ C := le_trans (Nat.cast_nonneg _) hC3
  have hnε3 : 0 ≤ (n : ℝ) ^ (ε / 3) := by positivity
  -- the three numbers of choices
  set x₁ : ℕ := R * d * R ^ 2 with hx₁
  set x₂ : ℕ := R + (R - 1) * d * R ^ 2 + R ^ 2 * d * R with hx₂
  set x₃ : ℕ := κ * d * R with hx₃
  have hR1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have q1 := qpow x₁ (by rw [hx₁]; push_cast; exact r1)
  have q2 := qpow x₂ (by rw [hx₂]; push_cast [hR1]; exact r2)
  have q3 := qpow x₃ (by rw [hx₃]; push_cast; exact r3)
  have hN₁ : (S1.card : ℝ) ≤ C * (n : ℝ) ^ (ε / 3) := by
    have h := card_restrictions (κ := κ) (L := C3 K d R) R
    have e : Fintype.card (C3 K d R) ^ R = (2 ^ k) ^ x₁ := by
      simp only [C3, Fintype.card_fun, Fintype.card_fin, hKcard, hx₁]; ring
    rw [e] at h
    calc (S1.card : ℝ) ≤ ((κ.choose R * (2 ^ k) ^ x₁ : ℕ) : ℝ) := by exact_mod_cast h
      _ = (κ.choose R : ℝ) * (((2 ^ k) ^ x₁ : ℕ) : ℝ) := by push_cast; ring
      _ ≤ C * (n : ℝ) ^ (ε / 3) := mul_le_mul hC1 q1 (by positivity) hCpos
  set NK : ℕ := Fintype.card ι * ((2 ^ k) ^ x₂) with hNK
  have hN₂ : (NK : ℝ) ≤ C * (n : ℝ) ^ (ε / 3) := by
    rw [hNK]; push_cast
    exact mul_le_mul hC2 (by exact_mod_cast q2) (by positivity) hCpos
  have hN₃ : ((J * (2 ^ k) ^ x₃ : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (ε / 3) := by
    push_cast
    exact mul_le_mul hC3 (by exact_mod_cast q3) (by positivity) hCpos
  have hlenL : L.length = NK * (m * (2 ^ k) ^ (1 + κ * R ^ 2)) := by
    rw [lenL, card_keys M R (fun k => (hM k).1), hcardPL]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, C3, hKcard, hNK, hx₂]
    ring
  have hlen3 : Ψ3.length ≤ (J * (2 ^ k) ^ x₃) * c₃ := by
    refine len3.trans (le_of_eq ?_)
    rw [card_univ]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hKcard, hx₃]
    ring
  have hc₂ : ((m * (2 ^ k) ^ (1 + κ * R ^ 2) : ℕ) : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (ε / 6) := by
    have h1 := Cost.players_few n t κ R δ₀ hn0 ht (by
      have : ((1 + κ * R ^ 2 : ℕ) : ℝ) / t = 1 / t * (1 + κ * R ^ 2) := by push_cast; ring
      rw [this]; exact hplay)
    rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (min_le_right _ _)
  have hc₁' : (c₁ : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (ε / 3) := Nat.floor_le (by positivity)
  have hc₃' : (c₃ : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (ε / 6) := Nat.floor_le (by positivity)
  have total := Cost.cost_sum n ε C m S1.card NK ((J * (2 ^ k) ^ x₃ : ℕ) : ℝ) c₁
    ((m * (2 ^ k) ^ (1 + κ * R ^ 2) : ℕ) : ℝ) c₃ hn1 hε (by positivity) hCpos hN₁ hN₂ hN₃ hc₁' hc₂ hc₃'
    (by positivity) (by positivity) (by positivity) (hn₃ n hn₃')
  calc ((L ++ (Ψ3 ++ Ψ1)).length : ℝ)
      = (L.length : ℝ) + Ψ3.length + Ψ1.length := by
        simp only [List.length_append]; push_cast; ring
    _ ≤ (S1.card : ℝ) * c₁ + (NK : ℝ) * ((m * (2 ^ k) ^ (1 + κ * R ^ 2) : ℕ) : ℝ) +
        ((J * (2 ^ k) ^ x₃ : ℕ) : ℝ) * c₃ := by
        rw [hlenL]
        have a1 : (Ψ1.length : ℝ) ≤ (S1.card : ℝ) * c₁ := by exact_mod_cast len1
        have a3 : (Ψ3.length : ℝ) ≤ ((J * (2 ^ k) ^ x₃ : ℕ) : ℝ) * c₃ := by exact_mod_cast hlen3
        push_cast at a3 ⊢
        linarith
    _ ≤ (m : ℝ) * (n : ℝ) ^ ε := by linarith

/-- **Proposition 7.1** (Fortnow's `PropLevel`), from Lemma 5.1 and the inductive step. -/
theorem propLevel : PropLevel := propLevel_of_step splitLemma levelStep

/-- **Lemma 2.1 of Fortnow's paper ("Lemma A", the protocol lemma for `NC¹`)**: every formula of
depth `a log n` has a protocol of cost `√n` for the block partitions of Section 2.1. This is the
communication lemma Kintali's §3 proves for trees. -/
theorem lemmaA : LemmaA := lemmaA_of_step splitLemma levelStep

end KBridge.Step
