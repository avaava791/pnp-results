import Mathlib

/-!
# Monotone DNF: transversal number against matching number and the number of shared variables

A monotone DNF (an OR of ANDs of distinct input variables, no empty term, single-variable terms
allowed) is modelled as a finite family `F : Finset (Finset V)` of nonempty finite sets of
variables (the terms).  Non-minimal terms (terms containing another term) are allowed.

* `shared F`   : the variables lying in at least two terms; `kNum F` is their number (`k`).
* `matchingNum F` (`ν`, written `r` in the source): the largest number of pairwise disjoint terms.
* `transversalNum F` (`τ`): the least size of a set of variables meeting every term.
* `MDNF k r = r + max_{0 ≤ t ≤ min k r} (k - t - ⌊k/(t+1)⌋)`.

Main results (no `sorry`; axioms: `propext`, `Classical.choice`, `Quot.sound`):

* `transversalNum_le_MDNF` : `τ(F) ≤ MDNF (k(F)) (ν(F))` for every family of nonempty terms,
  over an arbitrary type of variables.
* `exists_family_attaining` : for all `k` and `r ≥ 1` there is a family over `ℕ` of nonempty
  terms, an antichain (only minimal terms), with `k(F) = k`, `ν(F) = r`, `τ(F) = MDNF k r`.
* `isGreatest_MDNF` : `MDNF k r` is the greatest value of `τ` among families with given `k`, `r`.
* `transversalNumI_le_MDNF` : the upper bound when the same term may be written several times.
* `transversalNum_add_sqrt_le`, `exists_family_sqrt` (reviewer's addition, not in the source):
  `τ ≤ ν + k + 1 - ⌊√(4k+1)⌋`, attained whenever `ν ≥ max 1 ⌊√k⌋`.
* `matchingNum_le_transversalNum` : `ν ≤ τ` (weak duality).
* `isTransversal_iff_falsifies`, `witness_card_le_matchingNum`, `exists_witness_packing` :
  the link to the DNF as a Boolean function (deletions falsifying the output, disjoint witnesses).

The statement checked here is the one claimed in the Codex report
`evolve4/tsugi5-bridge/v8/round5/literature/REPORT.md` (commit 26baea22), section
「直接比較のための制限クラスの手計算」.  The proof of the upper bound follows that report
(projection to the shared variables, pigeonhole on an equipartition); the lower bound uses the
same extremal families but is organised around a padding lemma (adding fresh singleton terms).
-/

open Finset

namespace DnfFormula

variable {V : Type*} [DecidableEq V]

/-! ## Definitions -/

/-- Number of terms of `F` that contain the variable `v`. -/
def deg (F : Finset (Finset V)) (v : V) : ℕ := #{e ∈ F | v ∈ e}

/-- The shared variables: those lying in at least two terms. -/
def shared (F : Finset (Finset V)) : Finset V := {v ∈ F.biUnion id | 2 ≤ deg F v}

/-- `k`: the number of variables lying in at least two terms. -/
def kNum (F : Finset (Finset V)) : ℕ := #(shared F)

/-- A matching: a family of pairwise disjoint sets (Mathlib's `Set.PairwiseDisjoint`). -/
def IsMatching (M : Finset (Finset V)) : Prop := (M : Set (Finset V)).PairwiseDisjoint id

open Classical in
/-- `ν(F)`: the largest number of pairwise disjoint terms of `F`. -/
noncomputable def matchingNum (F : Finset (Finset V)) : ℕ :=
  (F.powerset.filter IsMatching).sup card

/-- A transversal (hitting set): a set of variables meeting every term. -/
def IsTransversal (F : Finset (Finset V)) (S : Finset V) : Prop := ∀ e ∈ F, (e ∩ S).Nonempty

/-- `τ(F)`: the least size of a transversal.  (If some term is empty there is no transversal
and the value is the junk value `sInf ∅ = 0`; every theorem below assumes nonempty terms.) -/
noncomputable def transversalNum (F : Finset (Finset V)) : ℕ :=
  sInf {n | ∃ S : Finset V, IsTransversal F S ∧ #S = n}

/-- The claimed extremal value `M_DNF(k,r) = r + max_{0 ≤ t ≤ min(k,r)} (k - t - ⌊k/(t+1)⌋)`.
The truncated subtraction is harmless: `t + k/(t+1) ≤ k` for `t ≤ k` (`add_div_succ_le`). -/
def MDNF (k r : ℕ) : ℕ := r + (range (min k r + 1)).sup fun t => k - t - k / (t + 1)

/-! ## Basic API for the definitions -/

omit [DecidableEq V] in
theorem isMatching_iff {M : Finset (Finset V)} :
    IsMatching M ↔ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f := by
  unfold IsMatching Set.PairwiseDisjoint Set.Pairwise
  simp [Function.onFun]

omit [DecidableEq V] in
theorem IsMatching.mono {M N : Finset (Finset V)} (hM : IsMatching M) (h : N ⊆ M) :
    IsMatching N :=
  Set.PairwiseDisjoint.subset hM (by exact_mod_cast h)

omit [DecidableEq V] in
/-- Every matching inside `F` has at most `ν(F)` members. -/
theorem IsMatching.card_le {F M : Finset (Finset V)} (hM : IsMatching M) (hMF : M ⊆ F) :
    #M ≤ matchingNum F := by
  classical
  unfold matchingNum
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hMF, hM⟩)

omit [DecidableEq V] in
/-- `ν(F)` is attained by a matching inside `F`. -/
theorem exists_isMatching_card_eq (F : Finset (Finset V)) :
    ∃ M ⊆ F, IsMatching M ∧ #M = matchingNum F := by
  classical
  have hne : (F.powerset.filter IsMatching).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset F, by simp [IsMatching]⟩⟩
  obtain ⟨M, hM, hsup⟩ := exists_mem_eq_sup _ hne card
  rw [mem_filter, mem_powerset] at hM
  exact ⟨M, hM.1, hM.2, by unfold matchingNum; exact hsup.symm⟩

/-- Every transversal has at least `τ(F)` elements. -/
theorem IsTransversal.card_ge {F : Finset (Finset V)} {S : Finset V} (hS : IsTransversal F S) :
    transversalNum F ≤ #S :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- If all terms are nonempty, `τ(F)` is attained by a transversal. -/
theorem exists_isTransversal_card_eq (F : Finset (Finset V)) (hF : ∀ e ∈ F, e.Nonempty) :
    ∃ S, IsTransversal F S ∧ #S = transversalNum F := by
  have hne : {n | ∃ S : Finset V, IsTransversal F S ∧ #S = n}.Nonempty := by
    refine ⟨_, F.biUnion id, ?_, rfl⟩
    intro e he
    obtain ⟨v, hv⟩ := hF e he
    exact ⟨v, mem_inter.2 ⟨hv, mem_biUnion.2 ⟨e, he, hv⟩⟩⟩
  exact Nat.sInf_mem hne

/-- A matching whose members all meet `S` has at most `#S` members. -/
theorem IsMatching.card_le_of_inter_nonempty {M : Finset (Finset V)} (hM : IsMatching M)
    {S : Finset V} (hS : ∀ e ∈ M, (e ∩ S).Nonempty) : #M ≤ #S := by
  have hdisj : (M : Set (Finset V)).PairwiseDisjoint fun e => e ∩ S := by
    intro e he f hf hef
    exact (hM he hf hef).mono inter_subset_left inter_subset_left
  have hsub : M.biUnion (fun e => e ∩ S) ⊆ S := by
    intro v hv
    obtain ⟨e, -, hve⟩ := mem_biUnion.1 hv
    exact (mem_inter.1 hve).2
  calc #M = ∑ _e ∈ M, 1 := card_eq_sum_ones M
    _ ≤ ∑ e ∈ M, #(e ∩ S) := sum_le_sum fun e he => card_pos.2 (hS e he)
    _ = #(M.biUnion fun e => e ∩ S) := (card_biUnion hdisj).symm
    _ ≤ #S := card_le_card hsub

/-- Weak duality `ν ≤ τ`. -/
theorem matchingNum_le_transversalNum (F : Finset (Finset V)) (hF : ∀ e ∈ F, e.Nonempty) :
    matchingNum F ≤ transversalNum F := by
  obtain ⟨M, hMF, hM, hMc⟩ := exists_isMatching_card_eq F
  obtain ⟨S, hS, hSc⟩ := exists_isTransversal_card_eq F hF
  rw [← hMc, ← hSc]
  exact hM.card_le_of_inter_nonempty fun e he => hS e (hMF he)

omit [DecidableEq V] in
/-- A nonempty family has matching number at least one. -/
theorem one_le_matchingNum {F : Finset (Finset V)} (h : F.Nonempty) : 1 ≤ matchingNum F := by
  obtain ⟨e, he⟩ := h
  have hM : IsMatching ({e} : Finset (Finset V)) := by
    rw [isMatching_iff]
    intro a ha b hb hab
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  have := hM.card_le (F := F) (singleton_subset_iff.2 he)
  rwa [card_singleton] at this

/-- A variable lying in two different terms is shared. -/
theorem mem_shared_of_mem {F : Finset (Finset V)} {e f : Finset V} (he : e ∈ F) (hf : f ∈ F)
    (hne : e ≠ f) {v : V} (hve : v ∈ e) (hvf : v ∈ f) : v ∈ shared F := by
  rw [shared, mem_filter]
  refine ⟨mem_biUnion.2 ⟨e, he, hve⟩, ?_⟩
  have hsub : ({e, f} : Finset (Finset V)) ⊆ {e ∈ F | v ∈ e} := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.2 ⟨he, hve⟩
    · exact mem_filter.2 ⟨hf, hvf⟩
  calc 2 = #({e, f} : Finset (Finset V)) := (card_pair hne).symm
    _ ≤ deg F v := card_le_card hsub

/-! ## Arithmetic of the formula -/

/-- `t + ⌊k/(t+1)⌋ ≤ k` for `t ≤ k`, so the bracket in `MDNF` is a true subtraction. -/
theorem add_div_succ_le {k t : ℕ} (h : t ≤ k) : t + k / (t + 1) ≤ k := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [Nat.div_eq_of_lt (Nat.lt_succ_self _)]
    exact le_rfl
  · obtain ⟨d, rfl⟩ : ∃ d, k = t + d + 1 := ⟨k - t - 1, by omega⟩
    have : (t + d + 1) / (t + 1) ≤ d + 1 := by
      apply Nat.div_le_of_le_mul
      nlinarith [Nat.zero_le (t * d)]
    omega

theorem le_MDNF (k r : ℕ) : r ≤ MDNF k r := Nat.le_add_right _ _

/-- Each admissible `t` gives a lower bound for `MDNF`. -/
theorem add_le_MDNF {k r t : ℕ} (htk : t ≤ k) (htr : t ≤ r) :
    r + (k - t - k / (t + 1)) ≤ MDNF k r := by
  unfold MDNF
  have hmem : t ∈ range (min k r + 1) := mem_range.2 (Nat.lt_succ_of_le (le_min htk htr))
  exact Nat.add_le_add_left (le_sup (f := fun t => k - t - k / (t + 1)) hmem) r

/-- The formula without truncated subtraction: `MDNF k r` is the greatest `m` such that
`m + t + ⌊k/(t+1)⌋ = r + k` for some `0 ≤ t ≤ min k r`, i.e. the greatest value of
`r + k - t - ⌊k/(t+1)⌋` computed in the integers. -/
theorem MDNF_isGreatest (k r : ℕ) :
    IsGreatest {m | ∃ t, t ≤ min k r ∧ m + t + k / (t + 1) = r + k} (MDNF k r) := by
  constructor
  · obtain ⟨t, htmem, hsup⟩ := exists_mem_eq_sup (range (min k r + 1)) ⟨0, by simp⟩
      (fun t => k - t - k / (t + 1))
    have ht : t ≤ min k r := Nat.lt_succ_iff.1 (mem_range.1 htmem)
    have hbr := add_div_succ_le (le_trans ht (min_le_left k r))
    refine ⟨t, ht, ?_⟩
    unfold MDNF
    rw [hsup]
    generalize k / (t + 1) = q at *
    omega
  · rintro m ⟨t, ht, hm⟩
    have h := add_le_MDNF (le_trans ht (min_le_left k r)) (le_trans ht (min_le_right k r))
    generalize k / (t + 1) = q at *
    omega

/-! ### Closed form: `max_t (k - t - ⌊k/(t+1)⌋) = k + 1 - ⌊√(4k+1)⌋`

Not part of the source claim; added by the reviewer.  It gives the `r`-free corollary
`τ ≤ ν + k + 1 - ⌊√(4k+1)⌋`, with equality possible whenever `ν ≥ ⌊√k⌋`. -/

/-- Each bracket is at most `k + 1 - ⌊√(4k+1)⌋`. -/
theorem bracket_add_sqrt_le {k t : ℕ} (h : t ≤ k) :
    (k - t - k / (t + 1)) + Nat.sqrt (4 * k + 1) ≤ k + 1 := by
  have hbr := add_div_succ_le h
  have hlt : k < (k / (t + 1) + 1) * (t + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).1 (Nat.lt_succ_self _)
  have hs : Nat.sqrt (4 * k + 1) < t + 1 + k / (t + 1) + 1 := by
    rw [Nat.sqrt_lt']
    generalize k / (t + 1) = q at *
    nlinarith [sq_nonneg ((t : ℤ) - q)]
  generalize k / (t + 1) = q at *
  omega

/-- Some `t ≤ min k ⌊√k⌋` attains `k + 1 - ⌊√(4k+1)⌋`. -/
theorem exists_bracket_eq (k : ℕ) : ∃ t, t ≤ k ∧ t ≤ Nat.sqrt k ∧
    (k - t - k / (t + 1)) + Nat.sqrt (4 * k + 1) = k + 1 := by
  obtain ⟨a, ha⟩ : ∃ a, Nat.sqrt k = a := ⟨_, rfl⟩
  have h1 : a * a ≤ k := ha ▸ Nat.sqrt_le k
  have h2 : k < (a + 1) * (a + 1) := ha ▸ Nat.lt_succ_sqrt k
  rw [ha]
  by_cases hc : k < a * a + a
  · have ha0 : 0 < a := by
      by_contra h0
      have : a = 0 := by omega
      subst this
      omega
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hq : k / (b + 1) = b + 1 := Nat.div_eq_of_lt_le (by linarith) (by nlinarith)
    have hsq : Nat.sqrt (4 * k + 1) = 2 * (b + 1) := by
      symm
      rw [Nat.eq_sqrt]
      constructor <;> nlinarith
    have hbk : b ≤ k := by nlinarith
    have hbr := add_div_succ_le hbk
    refine ⟨b, hbk, by omega, ?_⟩
    rw [hq, hsq] at *
    omega
  · have hq : k / (a + 1) = a := Nat.div_eq_of_lt_le (by nlinarith) (by linarith)
    have hsq : Nat.sqrt (4 * k + 1) = 2 * a + 1 := by
      symm
      rw [Nat.eq_sqrt]
      constructor <;> nlinarith
    have hak : a ≤ k := by nlinarith
    have hbr := add_div_succ_le hak
    refine ⟨a, hak, le_rfl, ?_⟩
    rw [hq, hsq] at *
    omega

/-- `M_DNF(k,r) ≤ r + k + 1 - ⌊√(4k+1)⌋` for all `k`, `r`. -/
theorem MDNF_add_sqrt_le (k r : ℕ) : MDNF k r + Nat.sqrt (4 * k + 1) ≤ r + k + 1 := by
  obtain ⟨t, htmem, hsup⟩ := exists_mem_eq_sup (range (min k r + 1)) ⟨0, by simp⟩
    (fun t => k - t - k / (t + 1))
  have ht : t ≤ min k r := Nat.lt_succ_iff.1 (mem_range.1 htmem)
  have h := bracket_add_sqrt_le (le_trans ht (min_le_left k r))
  unfold MDNF
  rw [hsup]
  omega

/-- `M_DNF(k,r) = r + k + 1 - ⌊√(4k+1)⌋` as soon as `r ≥ ⌊√k⌋`. -/
theorem MDNF_add_sqrt_eq {k r : ℕ} (hr : Nat.sqrt k ≤ r) :
    MDNF k r + Nat.sqrt (4 * k + 1) = r + k + 1 := by
  apply le_antisymm (MDNF_add_sqrt_le k r)
  obtain ⟨t, htk, hts, ht⟩ := exists_bracket_eq k
  have := add_le_MDNF htk (hts.trans hr)
  omega

/-! ## The upper bound -/

/-- Pigeonhole step.  Let every member of `G` meet `R`, let two different members of `G`
intersect only inside `R`, and let every matching in `G` have at most `t` members.  Then some
`S ⊆ R` with `#S ≤ #R - ⌊#R/(t+1)⌋` meets every member of `G`. -/
theorem exists_transversal_of_matching_le (G : Finset (Finset V)) (R : Finset V) (t : ℕ)
    (hne : ∀ e ∈ G, (e ∩ R).Nonempty)
    (hint : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → e ∩ f ⊆ R)
    (ht : ∀ M ⊆ G, IsMatching M → #M ≤ t) :
    ∃ S ⊆ R, #S + #R / (t + 1) ≤ #R ∧ IsTransversal G S := by
  by_cases h : t + 1 ≤ #R
  · obtain ⟨P, hPeq, hPcard⟩ := Finpartition.exists_equipartition_card_eq R (Nat.succ_ne_zero t) h
    -- some part contains no projection `e ∩ R`
    have hB : ∃ B ∈ P.parts, ∀ e ∈ G, ¬ e ∩ R ⊆ B := by
      by_contra hcon
      push Not at hcon
      choose! c hcG hcB using hcon
      have key : ∀ B ∈ P.parts, ∀ B' ∈ P.parts, B ≠ B' → c B ≠ c B' ∧ Disjoint (c B) (c B') := by
        intro B hB B' hB' hBB'
        have hd : Disjoint B B' := P.disjoint hB hB' hBB'
        have hcne : c B ≠ c B' := by
          intro heq
          obtain ⟨v, hv⟩ := hne (c B) (hcG B hB)
          have h1 : v ∈ B := hcB B hB hv
          have h2 : v ∈ B' := hcB B' hB' (heq ▸ hv)
          exact Finset.disjoint_left.1 hd h1 h2
        refine ⟨hcne, Finset.disjoint_left.2 fun v hv hv' => ?_⟩
        have hvR : v ∈ R := hint _ (hcG B hB) _ (hcG B' hB') hcne (mem_inter.2 ⟨hv, hv'⟩)
        exact Finset.disjoint_left.1 hd (hcB B hB (mem_inter.2 ⟨hv, hvR⟩))
          (hcB B' hB' (mem_inter.2 ⟨hv', hvR⟩))
      have hinj : Set.InjOn c (P.parts : Set (Finset V)) := by
        intro B hB B' hB' heq
        by_contra hBB'
        exact (key B hB B' hB' hBB').1 heq
      have hM : IsMatching (P.parts.image c) := by
        rw [isMatching_iff]
        intro x hx y hy hxy
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hx
        obtain ⟨B', hB', rfl⟩ := mem_image.1 hy
        exact (key B hB B' hB' fun hBB' => hxy (hBB' ▸ rfl)).2
      have hcard := ht (P.parts.image c) (image_subset_iff.2 hcG) hM
      rw [card_image_of_injOn hinj, hPcard] at hcard
      omega
    obtain ⟨B, hBP, hBG⟩ := hB
    have hBR : B ⊆ R := P.le hBP
    have hBcard : #R / (t + 1) ≤ #B := by
      have := hPeq.average_le_card_part hBP
      rwa [hPcard] at this
    refine ⟨R \ B, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset hBR]
      have := card_le_card hBR
      omega
    · intro e he
      obtain ⟨v, hv, hvB⟩ := not_subset.1 (hBG e he)
      rw [mem_inter] at hv
      exact ⟨v, mem_inter.2 ⟨hv.1, mem_sdiff.2 ⟨hv.2, hvB⟩⟩⟩
  · refine ⟨R, Subset.rfl, ?_, hne⟩
    rw [Nat.div_eq_of_lt (by omega)]
    exact le_rfl

/-- **Upper bound.**  For every monotone DNF with nonempty terms (non-minimal terms allowed),
`τ ≤ M_DNF(k, ν)`. -/
theorem transversalNum_le_MDNF (F : Finset (Finset V)) (hF : ∀ e ∈ F, e.Nonempty) :
    transversalNum F ≤ MDNF (kNum F) (matchingNum F) := by
  classical
  set R := shared F with hR
  -- terms without shared variables, and terms meeting the shared set
  set F0 := F.filter fun e => Disjoint e R with hF0
  set F1 := F.filter fun e => ¬ Disjoint e R with hF1
  obtain ⟨N, hNF1, hNM, hNcard⟩ := exists_isMatching_card_eq F1
  set t := matchingNum F1 with ht
  have hF1F : F1 ⊆ F := filter_subset _ _
  have hF0F : F0 ⊆ F := filter_subset _ _
  have hne1 : ∀ e ∈ F1, (e ∩ R).Nonempty := fun e he =>
    not_disjoint_iff_nonempty_inter.1 (mem_filter.1 he).2
  -- the pigeonhole step on `F1`
  obtain ⟨S, -, hScard, hStr⟩ := exists_transversal_of_matching_le F1 R t hne1
    (fun e he f hf hef v hv =>
      mem_shared_of_mem (hF1F he) (hF1F hf) hef (mem_inter.1 hv).1 (mem_inter.1 hv).2)
    (fun M hM hMm => hMm.card_le hM)
  -- one variable from each term of `F0`
  set pick : Finset V → Finset V := fun e => if h : e.Nonempty then {h.choose} else ∅ with hpick
  have hpick_sub : ∀ e, e.Nonempty → (e ∩ pick e).Nonempty := by
    intro e he
    refine ⟨he.choose, mem_inter.2 ⟨he.choose_spec, ?_⟩⟩
    simp [hpick, he]
  have hpick_card : ∀ e ∈ F0, #(pick e) ≤ 1 := by
    intro e _
    by_cases he : e.Nonempty <;> simp [hpick, he]
  have hT : IsTransversal F (S ∪ F0.biUnion pick) := by
    intro e he
    by_cases hd : Disjoint e R
    · obtain ⟨v, hv⟩ := hpick_sub e (hF e he)
      rw [mem_inter] at hv
      exact ⟨v, mem_inter.2 ⟨hv.1, mem_union_right _
        (mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, hd⟩, hv.2⟩)⟩⟩
    · obtain ⟨v, hv⟩ := hStr e (mem_filter.2 ⟨he, hd⟩)
      rw [mem_inter] at hv
      exact ⟨v, mem_inter.2 ⟨hv.1, mem_union_left _ hv.2⟩⟩
  have hτ : transversalNum F ≤ #S + #F0 := by
    calc transversalNum F ≤ #(S ∪ F0.biUnion pick) := hT.card_ge
      _ ≤ #S + #(F0.biUnion pick) := card_union_le _ _
      _ ≤ #S + #F0 * 1 := Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ hpick_card) _
      _ = #S + #F0 := by rw [Nat.mul_one]
  -- a matching of size `t + #F0` in `F`
  have hdisjR : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e R → Disjoint e f := by
    intro e he f hf hef hd
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    exact Finset.disjoint_left.1 hd hv (mem_shared_of_mem he hf hef hv hv')
  have hM : IsMatching (N ∪ F0) := by
    rw [isMatching_iff]
    intro e he f hf hef
    rcases mem_union.1 he with heN | he0
    · rcases mem_union.1 hf with hfN | hf0
      · exact hNM heN hfN hef
      · exact (hdisjR f (hF0F hf0) e (hF1F (hNF1 heN)) (Ne.symm hef)
          (mem_filter.1 hf0).2).symm
    · exact hdisjR e (hF0F he0) f
        (by rcases mem_union.1 hf with hfN | hf0
            · exact hF1F (hNF1 hfN)
            · exact hF0F hf0) hef (mem_filter.1 he0).2
  have hNF0 : Disjoint N F0 := by
    refine Finset.disjoint_left.2 fun e heN he0 => ?_
    exact (mem_filter.1 (hNF1 heN)).2 (mem_filter.1 he0).2
  have hr : t + #F0 ≤ matchingNum F := by
    have := hM.card_le (union_subset (hNF1.trans hF1F) hF0F)
    rwa [card_union_of_disjoint hNF0, hNcard] at this
  -- `t ≤ k`
  have htk : t ≤ kNum F := by
    rw [← hNcard]
    exact hNM.card_le_of_inter_nonempty fun e he => hne1 e (hNF1 he)
  have htr : t ≤ matchingNum F := le_trans (Nat.le_add_right _ _) hr
  have hbr := add_div_succ_le htk
  have hfin := add_le_MDNF htk htr
  have hk : #R = kNum F := rfl
  rw [hk] at hScard
  generalize kNum F / (t + 1) = q at *
  omega

/-! ## Adding a fresh singleton term -/

section Fresh

variable {F : Finset (Finset V)} {x : V}

omit [DecidableEq V] in
theorem singleton_notMem_of_fresh (hx : ∀ e ∈ F, x ∉ e) : ({x} : Finset V) ∉ F :=
  fun h => hx _ h (mem_singleton_self x)

theorem deg_insert_singleton_of_ne (v : V) (hv : v ≠ x) :
    deg (insert {x} F) v = deg F v := by
  unfold deg
  rw [filter_insert, ite_eq_right (by simpa using hv)]

theorem shared_insert_singleton (hx : ∀ e ∈ F, x ∉ e) :
    shared (insert {x} F) = shared F := by
  ext v
  by_cases hv : v = x
  · subst hv
    have h1 : v ∉ shared F := by
      intro h
      obtain ⟨e, he, hve⟩ := mem_biUnion.1 (mem_filter.1 h).1
      exact hx e he hve
    have h2 : v ∉ shared (insert {v} F) := by
      intro h
      have hdeg : 2 ≤ deg (insert {v} F) v := (mem_filter.1 h).2
      have hempty : F.filter (fun e => v ∈ e) = ∅ :=
        filter_eq_empty_iff.2 fun e he => hx e he
      unfold deg at hdeg
      rw [filter_insert, ite_eq_left (mem_singleton_self v), hempty] at hdeg
      simp at hdeg
    exact iff_of_false h2 h1
  · simp only [shared, mem_filter, mem_biUnion, mem_insert, id]
    rw [deg_insert_singleton_of_ne v hv]
    constructor
    · rintro ⟨⟨e, he | he, hve⟩, hd⟩
      · subst he
        exact absurd (mem_singleton.1 hve) hv
      · exact ⟨⟨e, he, hve⟩, hd⟩
    · rintro ⟨⟨e, he, hve⟩, hd⟩
      exact ⟨⟨e, Or.inr he, hve⟩, hd⟩

theorem matchingNum_insert_singleton (hx : ∀ e ∈ F, x ∉ e) :
    matchingNum (insert {x} F) = matchingNum F + 1 := by
  apply le_antisymm
  · obtain ⟨M, hMF, hM, hMc⟩ := exists_isMatching_card_eq (insert {x} F)
    have hsub : M.erase {x} ⊆ F := by
      intro e he
      rw [mem_erase] at he
      exact (mem_insert.1 (hMF he.2)).resolve_left he.1
    have h1 := (hM.mono (erase_subset _ _)).card_le hsub
    have h2 : #M ≤ #(M.erase {x}) + 1 := by
      have := card_erase_le (s := M) (a := ({x} : Finset V))
      by_cases hmem : ({x} : Finset V) ∈ M
      · rw [card_erase_of_mem hmem]
        omega
      · rw [erase_eq_of_notMem hmem]
        omega
    omega
  · obtain ⟨M, hMF, hM, hMc⟩ := exists_isMatching_card_eq F
    have hxM : ({x} : Finset V) ∉ M := fun h => singleton_notMem_of_fresh hx (hMF h)
    have hM' : IsMatching (insert {x} M) := by
      rw [isMatching_iff]
      intro e he f hf hef
      rcases mem_insert.1 he with rfl | heM
      · rcases mem_insert.1 hf with rfl | hfM
        · exact absurd rfl hef
        · exact disjoint_singleton_left.2 (hx f (hMF hfM))
      · rcases mem_insert.1 hf with rfl | hfM
        · exact disjoint_singleton_right.2 (hx e (hMF heM))
        · exact (isMatching_iff.1 hM) e heM f hfM hef
    have := hM'.card_le (insert_subset_insert _ hMF)
    rwa [card_insert_of_notMem hxM, hMc] at this

theorem transversalNum_insert_singleton (hF : ∀ e ∈ F, e.Nonempty) (hx : ∀ e ∈ F, x ∉ e) :
    transversalNum (insert {x} F) = transversalNum F + 1 := by
  have hF' : ∀ e ∈ insert {x} F, e.Nonempty := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact singleton_nonempty x
    · exact hF e he
  apply le_antisymm
  · obtain ⟨S, hS, hSc⟩ := exists_isTransversal_card_eq F hF
    have hT : IsTransversal (insert {x} F) (insert x S) := by
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact ⟨x, mem_inter.2 ⟨mem_singleton_self x, mem_insert_self x S⟩⟩
      · obtain ⟨v, hv⟩ := hS e he
        rw [mem_inter] at hv
        exact ⟨v, mem_inter.2 ⟨hv.1, mem_insert_of_mem hv.2⟩⟩
    calc transversalNum (insert {x} F) ≤ #(insert x S) := hT.card_ge
      _ ≤ #S + 1 := card_insert_le x S
      _ = transversalNum F + 1 := by rw [hSc]
  · obtain ⟨S, hS, hSc⟩ := exists_isTransversal_card_eq (insert {x} F) hF'
    have hxS : x ∈ S := by
      obtain ⟨v, hv⟩ := hS {x} (mem_insert_self _ _)
      rw [mem_inter, mem_singleton] at hv
      exact hv.1 ▸ hv.2
    have hT : IsTransversal F (S.erase x) := by
      intro e he
      obtain ⟨v, hv⟩ := hS e (mem_insert_of_mem he)
      rw [mem_inter] at hv
      have hvx : v ≠ x := fun h => hx e he (h ▸ hv.1)
      exact ⟨v, mem_inter.2 ⟨hv.1, mem_erase.2 ⟨hvx, hv.2⟩⟩⟩
    have h1 := hT.card_ge
    rw [card_erase_of_mem hxS] at h1
    have h2 : 0 < #S := card_pos.2 ⟨x, hxS⟩
    omega

theorem isAntichain_insert_singleton (hF : ∀ e ∈ F, e.Nonempty) (hx : ∀ e ∈ F, x ∉ e)
    (hA : IsAntichain (· ⊆ ·) (F : Set (Finset V))) :
    IsAntichain (· ⊆ ·) ((insert {x} F : Finset (Finset V)) : Set (Finset V)) := by
  intro e he f hf hef hsub
  rw [mem_coe, mem_insert] at he hf
  rcases he with rfl | he
  · rcases hf with rfl | hf
    · exact hef rfl
    · exact hx f hf (hsub (mem_singleton_self x))
  · rcases hf with rfl | hf
    · obtain ⟨v, hv⟩ := hF e he
      have hvx : v = x := mem_singleton.1 (hsub hv)
      exact hx e he (hvx ▸ hv)
    · exact hA (mem_coe.2 he) (mem_coe.2 hf) hef hsub

end Fresh

/-- Padding: over an infinite type of variables, `m` fresh singleton terms can be added; this
keeps the shared variables and raises both `ν` and `τ` by exactly `m`. -/
theorem exists_pad [Infinite V] (F : Finset (Finset V)) (hF : ∀ e ∈ F, e.Nonempty) (m : ℕ) :
    ∃ F' : Finset (Finset V), (∀ e ∈ F', e.Nonempty) ∧
      (IsAntichain (· ⊆ ·) (F : Set (Finset V)) → IsAntichain (· ⊆ ·) (F' : Set (Finset V))) ∧
      shared F' = shared F ∧ matchingNum F' = matchingNum F + m ∧
      transversalNum F' = transversalNum F + m := by
  induction m with
  | zero => exact ⟨F, hF, id, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨F', hF', hA, hs, hν, hτ⟩ := ih
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F'.biUnion id)
    have hx' : ∀ e ∈ F', x ∉ e := fun e he hxe => hx (mem_biUnion.2 ⟨e, he, hxe⟩)
    refine ⟨insert {x} F', ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases mem_insert.1 he with rfl | he
      · exact singleton_nonempty x
      · exact hF' e he
    · exact fun h => isAntichain_insert_singleton hF' hx' (hA h)
    · rw [shared_insert_singleton hx', hs]
    · rw [matchingNum_insert_singleton hx', hν, Nat.add_assoc]
    · rw [transversalNum_insert_singleton hF' hx', hτ, Nat.add_assoc]

/-! ## The extremal families -/

/-- Two terms sharing exactly the points `0, …, k-1`, each with one private point. -/
def sunflower (k : ℕ) : Finset (Finset ℕ) := {range (k + 1), insert (k + 1) (range k)}

theorem sunflower_ne (k : ℕ) : range (k + 1) ≠ insert (k + 1) (range k) := by
  intro h
  have : k ∈ insert (k + 1) (range k) := h ▸ self_mem_range_succ k
  simp at this

theorem sunflower_nonempty (k : ℕ) : ∀ e ∈ sunflower k, e.Nonempty := by
  intro e he
  rw [sunflower, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨k, self_mem_range_succ k⟩
  · exact ⟨k + 1, mem_insert_self _ _⟩

theorem sunflower_isAntichain (k : ℕ) :
    IsAntichain (· ⊆ ·) (sunflower k : Set (Finset ℕ)) := by
  intro e he f hf hef hsub
  rw [mem_coe, sunflower, mem_insert, mem_singleton] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · exact hef rfl
  · have := hsub (self_mem_range_succ k)
    simp at this
  · have := hsub (mem_insert_self (k + 1) (range k))
    simp at this
  · exact hef rfl

theorem shared_sunflower (k : ℕ) : shared (sunflower k) = range k := by
  ext v
  constructor
  · intro hv
    have hdeg : 2 ≤ deg (sunflower k) v := (mem_filter.1 hv).2
    by_contra hvk
    rw [mem_range] at hvk
    -- `v ≥ k` lies in at most one of the two terms
    have hsub : (sunflower k).filter (fun e => v ∈ e) ⊂ sunflower k := by
      refine (filter_ssubset).2 ?_
      by_cases hk : v = k
      · exact ⟨insert (k + 1) (range k), by simp [sunflower], by simp [hk]⟩
      · exact ⟨range (k + 1), by simp [sunflower], by simp; omega⟩
    have := card_lt_card hsub
    have hc : #(sunflower k) = 2 := card_pair (sunflower_ne k)
    unfold deg at hdeg
    omega
  · intro hv
    rw [mem_range] at hv
    exact mem_shared_of_mem (e := range (k + 1)) (f := insert (k + 1) (range k))
      (by simp [sunflower]) (by simp [sunflower]) (sunflower_ne k)
      (mem_range.2 (by omega)) (mem_insert_of_mem (mem_range.2 hv))

theorem matchingNum_sunflower {k : ℕ} (hk : 1 ≤ k) : matchingNum (sunflower k) = 1 := by
  apply le_antisymm
  · -- `{0}` is a transversal, so `ν ≤ τ ≤ 1`
    have hT : IsTransversal (sunflower k) {0} := by
      intro e he
      rw [sunflower, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, mem_inter.2 ⟨mem_insert_of_mem (mem_range.2 (by omega)), mem_singleton_self 0⟩⟩
    calc matchingNum (sunflower k) ≤ transversalNum (sunflower k) :=
          matchingNum_le_transversalNum _ (sunflower_nonempty k)
      _ ≤ #({0} : Finset ℕ) := hT.card_ge
      _ = 1 := card_singleton 0
  · have hM : IsMatching ({range (k + 1)} : Finset (Finset ℕ)) := by
      rw [isMatching_iff]
      intro e he f hf hef
      rw [mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hef
    have := hM.card_le (F := sunflower k) (by simp [sunflower])
    rwa [card_singleton] at this

/-- The complete `h`-uniform family on the points `0, …, k-1`. -/
def complete (k h : ℕ) : Finset (Finset ℕ) := powersetCard h (range k)

theorem complete_nonempty {k h : ℕ} (hh : 1 ≤ h) : ∀ e ∈ complete k h, e.Nonempty := by
  intro e he
  rw [complete, mem_powersetCard] at he
  exact card_pos.1 (by omega)

theorem complete_isAntichain (k h : ℕ) :
    IsAntichain (· ⊆ ·) (complete k h : Set (Finset ℕ)) := by
  intro e he f hf hef hsub
  rw [mem_coe, complete, mem_powersetCard] at he hf
  exact hef (eq_of_subset_of_card_le hsub (by omega))

theorem two_le_choose {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : 2 ≤ n.choose j := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h0 := Nat.choose_succ_succ' n' j'
  have h1 : 0 < n'.choose j' := Nat.choose_pos (by omega)
  have h2 : 0 < n'.choose (j' + 1) := Nat.choose_pos (by omega)
  omega

theorem shared_complete {k h : ℕ} (hh : 2 ≤ h) (hhk : h < k) :
    shared (complete k h) = range k := by
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.1 (mem_filter.1 hv).1
    rw [complete, mem_powersetCard] at he
    exact he.1 hve
  · intro hv
    have hvk : v < k := mem_range.1 hv
    -- the terms containing `v` include all `insert v a`, `a` an `(h-1)`-subset of the rest
    have hsub : (powersetCard (h - 1) ((range k).erase v)).image (insert v) ⊆
        (complete k h).filter (fun e => v ∈ e) := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      rw [mem_powersetCard] at ha
      have hva : v ∉ a := fun h => (mem_erase.1 (ha.1 h)).1 rfl
      refine mem_filter.2 ⟨?_, mem_insert_self v a⟩
      rw [complete, mem_powersetCard]
      refine ⟨insert_subset hv (ha.1.trans (erase_subset _ _)), ?_⟩
      rw [card_insert_of_notMem hva]
      omega
    have hinj : Set.InjOn (insert v)
        (powersetCard (h - 1) ((range k).erase v) : Set (Finset ℕ)) := by
      intro a ha b hb hab
      rw [mem_coe, mem_powersetCard] at ha hb
      have hva : v ∉ a := fun h => (mem_erase.1 (ha.1 h)).1 rfl
      have hvb : v ∉ b := fun h => (mem_erase.1 (hb.1 h)).1 rfl
      have hab' : insert v a = insert v b := hab
      rw [← erase_insert hva, ← erase_insert hvb, hab']
    have hcard : 2 ≤ #((powersetCard (h - 1) ((range k).erase v)).image (insert v)) := by
      rw [card_image_of_injOn hinj, card_powersetCard, card_erase_of_mem hv, card_range]
      exact two_le_choose (by omega) (by omega)
    have hmem : v ∈ (complete k h).biUnion id := by
      obtain ⟨e, he⟩ := card_pos.1 (lt_of_lt_of_le (by omega : 0 < 2) hcard)
      have := mem_filter.1 (hsub he)
      exact mem_biUnion.2 ⟨e, this.1, this.2⟩
    exact mem_filter.2 ⟨hmem, le_trans hcard (card_le_card hsub)⟩

/-- A matching in the complete `h`-uniform family on `k` points has at most `k / h` members. -/
theorem matchingNum_complete_mul_le (k h : ℕ) : matchingNum (complete k h) * h ≤ k := by
  obtain ⟨M, hMF, hM, hMc⟩ := exists_isMatching_card_eq (complete k h)
  have hsub : M.biUnion id ⊆ range k := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
    have := hMF he
    rw [complete, mem_powersetCard] at this
    exact this.1 hve
  have hsum : ∑ e ∈ M, #(id e) = #M * h := by
    apply sum_const_nat
    intro e he
    have := hMF he
    rw [complete, mem_powersetCard] at this
    exact this.2
  calc matchingNum (complete k h) * h = #M * h := by rw [hMc]
    _ = #(M.biUnion id) := by rw [card_biUnion hM, hsum]
    _ ≤ #(range k) := card_le_card hsub
    _ = k := card_range k

/-- A transversal of the complete `h`-uniform family on `k` points misses fewer than `h` points. -/
theorem lt_transversalNum_complete_add {k h : ℕ} (hh : 1 ≤ h) :
    k < transversalNum (complete k h) + h := by
  obtain ⟨S, hS, hSc⟩ := exists_isTransversal_card_eq (complete k h) (complete_nonempty hh)
  have hlt : #(range k \ S) < h := by
    by_contra hge
    obtain ⟨e, he, hec⟩ := exists_subset_card_eq (not_lt.1 hge)
    have hmem : e ∈ complete k h := by
      rw [complete, mem_powersetCard]
      exact ⟨he.trans sdiff_subset, hec⟩
    obtain ⟨v, hv⟩ := hS e hmem
    rw [mem_inter] at hv
    exact (mem_sdiff.1 (he hv.1)).2 hv.2
  have h1 : #(range k) ≤ #(range k \ S) + #S := card_le_card_sdiff_add_card
  rw [card_range] at h1
  omega

/-- Sanity check of the definitions on the triangle `{01, 02, 12}`: `k = 3`, `ν = 1`, `τ = 2`
(the smallest case where `τ > ν`). -/
example : kNum (complete 3 2) = 3 ∧ matchingNum (complete 3 2) = 1 ∧
    transversalNum (complete 3 2) = 2 := by
  have hk : kNum (complete 3 2) = 3 := by
    rw [kNum, shared_complete (by norm_num) (by norm_num), card_range]
  have hne := complete_nonempty (k := 3) (h := 2) (by norm_num)
  have h1 := matchingNum_complete_mul_le 3 2
  have h2 : 1 ≤ matchingNum (complete 3 2) := one_le_matchingNum ⟨{0, 1}, by decide⟩
  have h3 := lt_transversalNum_complete_add (k := 3) (h := 2) (by norm_num)
  have h4 := transversalNum_le_MDNF (complete 3 2) hne
  have h5 : matchingNum (complete 3 2) = 1 := by omega
  rw [hk, h5] at h4
  have h6 : MDNF 3 1 = 2 := by decide
  exact ⟨hk, h5, by omega⟩

/-! ## The lower bound -/

/-- For all `k` and `r ≥ 1` there is a family with `k` shared variables and `ν = r`. -/
theorem exists_family_kNum_matchingNum (k r : ℕ) (hr : 1 ≤ r) :
    ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e.Nonempty) ∧
      IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) ∧ kNum F = k ∧ matchingNum F = r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨F, hF, hA, hs, hν, -⟩ := exists_pad (∅ : Finset (Finset ℕ)) (by simp) r
    refine ⟨F, hF, hA (by simp), ?_, ?_⟩
    · rw [kNum, hs]
      simp [shared]
    · rw [hν]
      have h0 : matchingNum (∅ : Finset (Finset ℕ)) = 0 := by
        have := matchingNum_le_transversalNum (∅ : Finset (Finset ℕ)) (by simp)
        have h2 : transversalNum (∅ : Finset (Finset ℕ)) ≤ #(∅ : Finset ℕ) :=
          IsTransversal.card_ge (by intro e he; simp at he)
        simp at h2
        omega
      omega
  · obtain ⟨F, hF, hA, hs, hν, -⟩ := exists_pad (sunflower k) (sunflower_nonempty k) (r - 1)
    refine ⟨F, hF, hA (sunflower_isAntichain k), ?_, ?_⟩
    · rw [kNum, hs, shared_sunflower, card_range]
    · rw [hν, matchingNum_sunflower hk]
      omega

/-- Parametric lower bound: for `1 ≤ t ≤ r` with `t + ⌊k/(t+1)⌋ < k` the complete
`h`-uniform family on `k` points, `h = ⌊k/(t+1)⌋ + 1`, padded with private singleton terms,
has `k` shared variables, `ν = r` and `τ ≥ r + (k - t - ⌊k/(t+1)⌋)`. -/
theorem exists_family_ge (k r t : ℕ) (ht1 : 1 ≤ t) (htr : t ≤ r) (hlt : t + k / (t + 1) < k) :
    ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e.Nonempty) ∧
      IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) ∧ kNum F = k ∧ matchingNum F = r ∧
      r + (k - t - k / (t + 1)) ≤ transversalNum F := by
  obtain ⟨q, hq⟩ : ∃ q, k / (t + 1) = q := ⟨_, rfl⟩
  have h2 : k < (q + 1) * (t + 1) := by
    rw [← hq]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).1 (Nat.lt_succ_self _)
  have hq1 : 1 ≤ q := by
    rw [← hq, Nat.le_div_iff_mul_le (Nat.succ_pos t)]
    omega
  rw [hq] at hlt ⊢
  have hν0 : matchingNum (complete k (q + 1)) ≤ t := by
    have h1 := matchingNum_complete_mul_le k (q + 1)
    by_contra hcon
    have h3 : (t + 1) * (q + 1) ≤ matchingNum (complete k (q + 1)) * (q + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm] at h2
    omega
  have hτ0 := lt_transversalNum_complete_add (k := k) (h := q + 1) (by omega)
  obtain ⟨F, hF, hA, hs, hν, hτ⟩ := exists_pad (complete k (q + 1))
    (complete_nonempty (by omega)) (r - matchingNum (complete k (q + 1)))
  refine ⟨F, hF, hA (complete_isAntichain k (q + 1)), ?_, ?_, ?_⟩
  · rw [kNum, hs, shared_complete (by omega) (by omega), card_range]
  · rw [hν]
    omega
  · rw [hτ]
    omega

/-- **Lower bound.**  For all `k` and `r ≥ 1` some monotone DNF with only minimal terms has
exactly `k` shared variables, matching number `r` and transversal number `M_DNF(k,r)`. -/
theorem exists_family_attaining (k r : ℕ) (hr : 1 ≤ r) :
    ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e.Nonempty) ∧
      IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) ∧
      kNum F = k ∧ matchingNum F = r ∧ transversalNum F = MDNF k r := by
  obtain ⟨t, htmem, hsup⟩ := exists_mem_eq_sup (range (min k r + 1)) ⟨0, by simp⟩
    (fun t => k - t - k / (t + 1))
  have hM : MDNF k r = r + (k - t - k / (t + 1)) := by
    unfold MDNF
    rw [hsup]
  have htk : t ≤ k := by
    have := mem_range.1 htmem
    omega
  have htr : t ≤ r := by
    have := mem_range.1 htmem
    omega
  by_cases hpos : k - t - k / (t + 1) = 0
  · obtain ⟨F, hF, hA, hk, hν⟩ := exists_family_kNum_matchingNum k r hr
    refine ⟨F, hF, hA, hk, hν, le_antisymm ?_ ?_⟩
    · have := transversalNum_le_MDNF F hF
      rwa [hk, hν] at this
    · have := matchingNum_le_transversalNum F hF
      rw [hM, hpos]
      omega
  · have hlt : t + k / (t + 1) < k := by omega
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      subst this
      simp at hpos
    obtain ⟨F, hF, hA, hk, hν, hτ⟩ := exists_family_ge k r t ht1 htr hlt
    refine ⟨F, hF, hA, hk, hν, le_antisymm ?_ ?_⟩
    · have := transversalNum_le_MDNF F hF
      rwa [hk, hν] at this
    · rw [hM]
      exact hτ

/-- **The exact formula.**  For all `k` and `r ≥ 1`, `M_DNF(k,r)` is the greatest transversal
number of a monotone DNF (family of nonempty terms over `ℕ`) with `k` shared variables and
matching number `r`. -/
theorem isGreatest_MDNF (k r : ℕ) (hr : 1 ≤ r) :
    IsGreatest {τ | ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e.Nonempty) ∧ kNum F = k ∧
      matchingNum F = r ∧ transversalNum F = τ} (MDNF k r) := by
  constructor
  · obtain ⟨F, hF, -, hk, hν, hτ⟩ := exists_family_attaining k r hr
    exact ⟨F, hF, hk, hν, hτ⟩
  · rintro τ ⟨F, hF, hk, hν, rfl⟩
    have := transversalNum_le_MDNF F hF
    rwa [hk, hν] at this

/-- The same with only minimal terms (clutters): the maximum does not change. -/
theorem isGreatest_MDNF_antichain (k r : ℕ) (hr : 1 ≤ r) :
    IsGreatest {τ | ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e.Nonempty) ∧
      IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) ∧ kNum F = k ∧
      matchingNum F = r ∧ transversalNum F = τ} (MDNF k r) := by
  constructor
  · exact exists_family_attaining k r hr
  · rintro τ ⟨F, hF, -, hk, hν, rfl⟩
    have := transversalNum_le_MDNF F hF
    rwa [hk, hν] at this

/-- **Corollary (closed form, reviewer's addition).**  For every monotone DNF with nonempty
terms, `τ ≤ ν + k + 1 - ⌊√(4k+1)⌋`. -/
theorem transversalNum_add_sqrt_le (F : Finset (Finset V)) (hF : ∀ e ∈ F, e.Nonempty) :
    transversalNum F + Nat.sqrt (4 * kNum F + 1) ≤ matchingNum F + kNum F + 1 := by
  have h1 := transversalNum_le_MDNF F hF
  have h2 := MDNF_add_sqrt_le (kNum F) (matchingNum F)
  omega

/-- The closed-form bound is attained for all `k` and all `r ≥ max 1 ⌊√k⌋`. -/
theorem exists_family_sqrt (k r : ℕ) (hr : 1 ≤ r) (hkr : Nat.sqrt k ≤ r) :
    ∃ F : Finset (Finset ℕ), (∀ e ∈ F, e.Nonempty) ∧
      IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) ∧ kNum F = k ∧ matchingNum F = r ∧
      transversalNum F + Nat.sqrt (4 * k + 1) = r + k + 1 := by
  obtain ⟨F, hF, hA, hk, hν, hτ⟩ := exists_family_attaining k r hr
  exact ⟨F, hF, hA, hk, hν, by rw [hτ]; exact MDNF_add_sqrt_eq hkr⟩

/-! ## Link to the DNF as a Boolean function -/

/-- The value of the DNF when exactly the variables in `S` are true: some term is contained
in `S`.  A set `S` with `eval F S` is a witness (true-input set making the output true). -/
def eval (F : Finset (Finset V)) (S : Finset V) : Prop := ∃ e ∈ F, e ⊆ S

/-- `D` is a transversal iff no input avoiding `D` makes the DNF true, i.e. deleting `D`
(from any input, in particular the all-true one) falsifies the output. -/
theorem isTransversal_iff_falsifies {F : Finset (Finset V)} {D : Finset V} :
    IsTransversal F D ↔ ∀ S : Finset V, Disjoint S D → ¬ eval F S := by
  constructor
  · rintro hD S hS ⟨e, he, heS⟩
    obtain ⟨v, hv⟩ := hD e he
    rw [mem_inter] at hv
    exact Finset.disjoint_left.1 hS (heS hv.1) hv.2
  · intro h e he
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hcon
    exact h e hcon ⟨e, he, Subset.rfl⟩

/-- With finitely many variables: `D` is a transversal iff the all-true input with `D`
deleted makes the DNF false. -/
theorem isTransversal_iff_not_eval_compl [Fintype V] {F : Finset (Finset V)} {D : Finset V} :
    IsTransversal F D ↔ ¬ eval F (univ \ D) := by
  rw [isTransversal_iff_falsifies]
  constructor
  · intro h
    exact h _ sdiff_disjoint
  · rintro h S hS ⟨e, he, heS⟩
    refine h ⟨e, he, fun v hv => mem_sdiff.2 ⟨mem_univ v, fun hvD => ?_⟩⟩
    exact Finset.disjoint_left.1 hS (heS hv) hvD

/-- Pairwise disjoint witnesses are at most `ν(F)` in number. -/
theorem witness_card_le_matchingNum {F : Finset (Finset V)} (hF : ∀ e ∈ F, e.Nonempty)
    {W : Finset (Finset V)} (hW : IsMatching W) (hWe : ∀ S ∈ W, eval F S) :
    #W ≤ matchingNum F := by
  choose! c hcF hcS using hWe
  have key : ∀ S ∈ W, ∀ S' ∈ W, S ≠ S' → c S ≠ c S' ∧ Disjoint (c S) (c S') := by
    intro S hS S' hS' hne
    have hd : Disjoint (c S) (c S') := (hW hS hS' hne).mono (hcS S hS) (hcS S' hS')
    refine ⟨fun heq => ?_, hd⟩
    obtain ⟨v, hv⟩ := hF _ (hcF S hS)
    exact Finset.disjoint_left.1 hd hv (heq ▸ hv)
  have hinj : Set.InjOn c (W : Set (Finset V)) := by
    intro S hS S' hS' heq
    by_contra hne
    exact (key S hS S' hS' hne).1 heq
  have hM : IsMatching (W.image c) := by
    rw [isMatching_iff]
    intro x hx y hy hxy
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hx
    obtain ⟨S', hS', rfl⟩ := mem_image.1 hy
    exact (key S hS S' hS' fun h => hxy (h ▸ rfl)).2
  have := hM.card_le (image_subset_iff.2 hcF)
  rwa [card_image_of_injOn hinj] at this

omit [DecidableEq V] in
/-- `ν(F)` pairwise disjoint witnesses exist. -/
theorem exists_witness_packing (F : Finset (Finset V)) :
    ∃ W : Finset (Finset V), IsMatching W ∧ (∀ S ∈ W, eval F S) ∧ #W = matchingNum F := by
  obtain ⟨M, hMF, hM, hMc⟩ := exists_isMatching_card_eq F
  exact ⟨M, hM, fun S hS => ⟨S, hMF hS, Subset.rfl⟩, hMc⟩

/-! ## Repeated terms (indexed families)

The same upper bound when the terms are given as an indexed family `e : ι → Finset V` over a
finite index set `I`, so that the same term may be written several times (two AND gates with
the same inputs).  Degrees, matchings and `k` are then counted by index.  For `ι = Finset V`
and `e = id` these are literally the notions above (`sharedI_id`, `matchingNumI_id`,
`transversalNumI_id`). -/

section Indexed

variable {ι : Type*} [DecidableEq ι]

/-- Number of indices `i ∈ I` whose term `e i` contains `v`. -/
def degI (I : Finset ι) (e : ι → Finset V) (v : V) : ℕ := #{i ∈ I | v ∈ e i}

/-- Variables lying in the terms of at least two indices. -/
def sharedI (I : Finset ι) (e : ι → Finset V) : Finset V := {v ∈ I.biUnion e | 2 ≤ degI I e v}

/-- A set of indices whose terms are pairwise disjoint. -/
def IsMatchingI (e : ι → Finset V) (J : Finset ι) : Prop := (J : Set ι).PairwiseDisjoint e

open Classical in
/-- The largest number of indices in `I` with pairwise disjoint terms. -/
noncomputable def matchingNumI (I : Finset ι) (e : ι → Finset V) : ℕ :=
  (I.powerset.filter (IsMatchingI e)).sup card

/-- A set of variables meeting the term of every index in `I`. -/
def IsTransversalI (I : Finset ι) (e : ι → Finset V) (S : Finset V) : Prop :=
  ∀ i ∈ I, (e i ∩ S).Nonempty

/-- The least size of a transversal of the indexed family. -/
noncomputable def transversalNumI (I : Finset ι) (e : ι → Finset V) : ℕ :=
  sInf {n | ∃ S : Finset V, IsTransversalI I e S ∧ #S = n}

theorem sharedI_id (F : Finset (Finset V)) : sharedI F id = shared F := rfl

omit [DecidableEq V] in
theorem matchingNumI_id (F : Finset (Finset V)) : matchingNumI F id = matchingNum F := rfl

theorem transversalNumI_id (F : Finset (Finset V)) : transversalNumI F id = transversalNum F :=
  rfl

omit [DecidableEq V] [DecidableEq ι] in
theorem IsMatchingI.card_le {I J : Finset ι} {e : ι → Finset V} (hJ : IsMatchingI e J)
    (hJI : J ⊆ I) : #J ≤ matchingNumI I e := by
  classical
  unfold matchingNumI
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hJI, hJ⟩)

omit [DecidableEq V] [DecidableEq ι] in
theorem exists_isMatchingI_card_eq (I : Finset ι) (e : ι → Finset V) :
    ∃ J ⊆ I, IsMatchingI e J ∧ #J = matchingNumI I e := by
  classical
  have hne : (I.powerset.filter (IsMatchingI e)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset I, by simp [IsMatchingI]⟩⟩
  obtain ⟨J, hJ, hsup⟩ := exists_mem_eq_sup _ hne card
  rw [mem_filter, mem_powerset] at hJ
  exact ⟨J, hJ.1, hJ.2, by unfold matchingNumI; exact hsup.symm⟩

omit [DecidableEq ι] in
theorem IsMatchingI.card_le_of_inter_nonempty {J : Finset ι} {e : ι → Finset V}
    (hJ : IsMatchingI e J) {S : Finset V} (hS : ∀ i ∈ J, (e i ∩ S).Nonempty) : #J ≤ #S := by
  have hdisj : (J : Set ι).PairwiseDisjoint fun i => e i ∩ S := by
    intro i hi j hj hij
    exact (hJ hi hj hij).mono inter_subset_left inter_subset_left
  have hsub : J.biUnion (fun i => e i ∩ S) ⊆ S := by
    intro v hv
    obtain ⟨i, -, hvi⟩ := mem_biUnion.1 hv
    exact (mem_inter.1 hvi).2
  calc #J = ∑ _i ∈ J, 1 := card_eq_sum_ones J
    _ ≤ ∑ i ∈ J, #(e i ∩ S) := sum_le_sum fun i hi => card_pos.2 (hS i hi)
    _ = #(J.biUnion fun i => e i ∩ S) := (card_biUnion hdisj).symm
    _ ≤ #S := card_le_card hsub

theorem mem_sharedI_of_mem {I : Finset ι} {e : ι → Finset V} {i j : ι} (hi : i ∈ I)
    (hj : j ∈ I) (hne : i ≠ j) {v : V} (hvi : v ∈ e i) (hvj : v ∈ e j) : v ∈ sharedI I e := by
  rw [sharedI, mem_filter]
  refine ⟨mem_biUnion.2 ⟨i, hi, hvi⟩, ?_⟩
  have hsub : ({i, j} : Finset ι) ⊆ {i ∈ I | v ∈ e i} := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.2 ⟨hi, hvi⟩
    · exact mem_filter.2 ⟨hj, hvj⟩
  calc 2 = #({i, j} : Finset ι) := (card_pair hne).symm
    _ ≤ degI I e v := card_le_card hsub

/-- Pigeonhole step for indexed families. -/
theorem exists_transversalI_of_matching_le (G : Finset ι) (e : ι → Finset V) (R : Finset V)
    (t : ℕ) (hne : ∀ i ∈ G, (e i ∩ R).Nonempty)
    (hint : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → e i ∩ e j ⊆ R)
    (ht : ∀ J ⊆ G, IsMatchingI e J → #J ≤ t) :
    ∃ S ⊆ R, #S + #R / (t + 1) ≤ #R ∧ IsTransversalI G e S := by
  by_cases h : t + 1 ≤ #R
  · obtain ⟨P, hPeq, hPcard⟩ := Finpartition.exists_equipartition_card_eq R (Nat.succ_ne_zero t) h
    have hB : ∃ B ∈ P.parts, ∀ i ∈ G, ¬ e i ∩ R ⊆ B := by
      by_contra hcon
      push Not at hcon
      -- `ι` is nonempty here (some part exists), so a choice function `c` can be total
      obtain ⟨B₀, hB₀⟩ : P.parts.Nonempty := card_pos.1 (by rw [hPcard]; exact Nat.succ_pos t)
      obtain ⟨i₀, -, -⟩ := hcon B₀ hB₀
      have : Nonempty ι := ⟨i₀⟩
      choose! c hcG hcB using hcon
      have key : ∀ B ∈ P.parts, ∀ B' ∈ P.parts, B ≠ B' →
          c B ≠ c B' ∧ Disjoint (e (c B)) (e (c B')) := by
        intro B hB B' hB' hBB'
        have hd : Disjoint B B' := P.disjoint hB hB' hBB'
        have hcne : c B ≠ c B' := by
          intro heq
          obtain ⟨v, hv⟩ := hne (c B) (hcG B hB)
          have h1 : v ∈ B := hcB B hB hv
          have h2 : v ∈ B' := hcB B' hB' (heq ▸ hv)
          exact Finset.disjoint_left.1 hd h1 h2
        refine ⟨hcne, Finset.disjoint_left.2 fun v hv hv' => ?_⟩
        have hvR : v ∈ R := hint _ (hcG B hB) _ (hcG B' hB') hcne (mem_inter.2 ⟨hv, hv'⟩)
        exact Finset.disjoint_left.1 hd (hcB B hB (mem_inter.2 ⟨hv, hvR⟩))
          (hcB B' hB' (mem_inter.2 ⟨hv', hvR⟩))
      have hinj : Set.InjOn c (P.parts : Set (Finset V)) := by
        intro B hB B' hB' heq
        by_contra hBB'
        exact (key B hB B' hB' hBB').1 heq
      have hM : IsMatchingI e (P.parts.image c) := by
        intro x hx y hy hxy
        obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        obtain ⟨B', hB', rfl⟩ := mem_image.1 (mem_coe.1 hy)
        exact (key B hB B' hB' fun hBB' => hxy (hBB' ▸ rfl)).2
      have hcard := ht (P.parts.image c) (image_subset_iff.2 hcG) hM
      rw [card_image_of_injOn hinj, hPcard] at hcard
      omega
    obtain ⟨B, hBP, hBG⟩ := hB
    have hBR : B ⊆ R := P.le hBP
    have hBcard : #R / (t + 1) ≤ #B := by
      have := hPeq.average_le_card_part hBP
      rwa [hPcard] at this
    refine ⟨R \ B, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset hBR]
      have := card_le_card hBR
      omega
    · intro i hi
      obtain ⟨v, hv, hvB⟩ := not_subset.1 (hBG i hi)
      rw [mem_inter] at hv
      exact ⟨v, mem_inter.2 ⟨hv.1, mem_sdiff.2 ⟨hv.2, hvB⟩⟩⟩
  · refine ⟨R, Subset.rfl, ?_, hne⟩
    rw [Nat.div_eq_of_lt (by omega)]
    exact le_rfl

/-- **Upper bound with repeated terms.**  `τ ≤ M_DNF(k, ν)` for every indexed family of
nonempty terms, with `k` and `ν` counted by index. -/
theorem transversalNumI_le_MDNF (I : Finset ι) (e : ι → Finset V)
    (hne : ∀ i ∈ I, (e i).Nonempty) :
    transversalNumI I e ≤ MDNF #(sharedI I e) (matchingNumI I e) := by
  classical
  set R := sharedI I e with hR
  set I0 := I.filter fun i => Disjoint (e i) R with hI0
  set I1 := I.filter fun i => ¬ Disjoint (e i) R with hI1
  obtain ⟨N, hNI1, hNM, hNcard⟩ := exists_isMatchingI_card_eq I1 e
  set t := matchingNumI I1 e with ht
  have hI1I : I1 ⊆ I := filter_subset _ _
  have hI0I : I0 ⊆ I := filter_subset _ _
  have hne1 : ∀ i ∈ I1, (e i ∩ R).Nonempty := fun i hi =>
    not_disjoint_iff_nonempty_inter.1 (mem_filter.1 hi).2
  obtain ⟨S, -, hScard, hStr⟩ := exists_transversalI_of_matching_le I1 e R t hne1
    (fun i hi j hj hij v hv =>
      mem_sharedI_of_mem (hI1I hi) (hI1I hj) hij (mem_inter.1 hv).1 (mem_inter.1 hv).2)
    (fun J hJ hJm => hJm.card_le hJ)
  set pick : ι → Finset V := fun i => if h : (e i).Nonempty then {h.choose} else ∅ with hpick
  have hpick_sub : ∀ i, (e i).Nonempty → (e i ∩ pick i).Nonempty := by
    intro i hi
    refine ⟨hi.choose, mem_inter.2 ⟨hi.choose_spec, ?_⟩⟩
    simp [hpick, hi]
  have hpick_card : ∀ i ∈ I0, #(pick i) ≤ 1 := by
    intro i _
    by_cases hi : (e i).Nonempty <;> simp [hpick, hi]
  have hT : IsTransversalI I e (S ∪ I0.biUnion pick) := by
    intro i hi
    by_cases hd : Disjoint (e i) R
    · obtain ⟨v, hv⟩ := hpick_sub i (hne i hi)
      rw [mem_inter] at hv
      exact ⟨v, mem_inter.2 ⟨hv.1, mem_union_right _
        (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hd⟩, hv.2⟩)⟩⟩
    · obtain ⟨v, hv⟩ := hStr i (mem_filter.2 ⟨hi, hd⟩)
      rw [mem_inter] at hv
      exact ⟨v, mem_inter.2 ⟨hv.1, mem_union_left _ hv.2⟩⟩
  have hτ : transversalNumI I e ≤ #S + #I0 := by
    calc transversalNumI I e ≤ #(S ∪ I0.biUnion pick) := Nat.sInf_le ⟨_, hT, rfl⟩
      _ ≤ #S + #(I0.biUnion pick) := card_union_le _ _
      _ ≤ #S + #I0 * 1 := Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ hpick_card) _
      _ = #S + #I0 := by rw [Nat.mul_one]
  have hdisjR : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (e i) R → Disjoint (e i) (e j) := by
    intro i hi j hj hij hd
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    exact Finset.disjoint_left.1 hd hv (mem_sharedI_of_mem hi hj hij hv hv')
  have hM : IsMatchingI e (N ∪ I0) := by
    intro i hi j hj hij
    rw [mem_coe] at hi hj
    rcases mem_union.1 hi with hiN | hi0
    · rcases mem_union.1 hj with hjN | hj0
      · exact hNM hiN hjN hij
      · exact (hdisjR j (hI0I hj0) i (hI1I (hNI1 hiN)) (Ne.symm hij)
          (mem_filter.1 hj0).2).symm
    · exact hdisjR i (hI0I hi0) j
        (by rcases mem_union.1 hj with hjN | hj0
            · exact hI1I (hNI1 hjN)
            · exact hI0I hj0) hij (mem_filter.1 hi0).2
  have hNI0 : Disjoint N I0 := by
    refine Finset.disjoint_left.2 fun i hiN hi0 => ?_
    exact (mem_filter.1 (hNI1 hiN)).2 (mem_filter.1 hi0).2
  have hr : t + #I0 ≤ matchingNumI I e := by
    have := hM.card_le (union_subset (hNI1.trans hI1I) hI0I)
    rwa [card_union_of_disjoint hNI0, hNcard] at this
  have htk : t ≤ #R := by
    rw [← hNcard]
    exact hNM.card_le_of_inter_nonempty fun i hi => hne1 i (hNI1 hi)
  have htr : t ≤ matchingNumI I e := le_trans (Nat.le_add_right _ _) hr
  have hbr := add_div_succ_le htk
  have hfin := add_le_MDNF htk htr
  generalize #R / (t + 1) = q at *
  omega

end Indexed

/-! ## Values of the formula -/

theorem MDNF_zero (r : ℕ) : MDNF 0 r = r := by
  simp [MDNF]

example : MDNF 1 1 = 1 ∧ MDNF 2 3 = 3 ∧ MDNF 3 1 = 2 ∧ MDNF 5 1 = 3 ∧ MDNF 7 1 = 4 := by decide
/-- The three values quoted in the source table (`r = 15`, `k = 8, 10, 12`). -/
example : MDNF 8 15 = 19 ∧ MDNF 10 15 = 20 ∧ MDNF 12 15 = 21 := by decide

end DnfFormula

/-! ## Axiom audit -/

#print axioms DnfFormula.transversalNum_le_MDNF
#print axioms DnfFormula.exists_family_attaining
#print axioms DnfFormula.isGreatest_MDNF
#print axioms DnfFormula.isGreatest_MDNF_antichain
#print axioms DnfFormula.transversalNumI_le_MDNF
#print axioms DnfFormula.MDNF_isGreatest
#print axioms DnfFormula.transversalNum_add_sqrt_le
#print axioms DnfFormula.exists_family_sqrt
#print axioms DnfFormula.matchingNum_le_transversalNum
#print axioms DnfFormula.isTransversal_iff_falsifies
#print axioms DnfFormula.isTransversal_iff_not_eval_compl
#print axioms DnfFormula.witness_card_le_matchingNum
#print axioms DnfFormula.exists_witness_packing
