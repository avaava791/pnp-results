import Mathlib

/-!
# Conjecture 4 of Filmus–Hirsch–Kurz–Ihringer–Riazanov–Smal–Vinyals, case n = 4
(arXiv:2212.14685v4, §3.2)

"Conjecture 4: If n ≥ 3 then for all q ≥ 2, the minimal size of a tight irreducible subcube
partition of {0, . . . , q − 1}^n is (n − 1)q(q − 1) + 1."

The paper proves the upper bound for all n, q (Theorem 3.3), the case n = 3 (via Lemma 3.6),
and reports a computer verification for n = 4, q ≤ 6. This file fixes n = 4: the claim is
that every tight irreducible subcube partition of {0, …, q − 1}^4 has at least
3q(q − 1) + 1 parts.
Definitions follow Definitions 2.2, 2.3 and 3.1 of the paper.
-/

namespace Subcube

/-- A subcube of `{0,…,q−1}^n`: each coordinate is fixed (`some b`) or free (`none` = ∗). -/
abbrev Cube (q n : ℕ) := Fin n → Option (Fin q)

/-- The set of points of a subcube. -/
def Cube.pts {q n : ℕ} (s : Cube q n) : Set (Fin n → Fin q) :=
  {x | ∀ i, s i = none ∨ s i = some (x i)}

/-- `F` is a subcube partition: its subcubes are pairwise disjoint and cover the cube. -/
def IsPartition {q n : ℕ} (F : Finset (Cube q n)) : Prop :=
  (∀ s ∈ F, ∀ t ∈ F, s ≠ t → Disjoint s.pts t.pts) ∧ ∀ x, ∃ s ∈ F, x ∈ s.pts

/-- Reducible (Definition 2.2): some `G ⊆ F` with `1 < |G| < |F|` has a subcube as its union. -/
def Reducible {q n : ℕ} (F : Finset (Cube q n)) : Prop :=
  ∃ G ⊆ F, 1 < G.card ∧ G.card < F.card ∧ ∃ c : Cube q n, c.pts = ⋃ s ∈ G, s.pts

/-- Tight (Definition 2.3): every coordinate is mentioned by some subcube. -/
def Tight {q n : ℕ} (F : Finset (Cube q n)) : Prop := ∀ i : Fin n, ∃ s ∈ F, s i ≠ none

end Subcube

open Subcube

/-- Positive answer for n = 4: the lower bound of Conjecture 4 holds for every q. -/
def QPos : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ F : Finset (Cube q 4), IsPartition F → ¬ Reducible F → Tight F →
    3 * q * (q - 1) + 1 ≤ F.card

/-- Negative answer: for some q ≥ 2 there is a smaller tight irreducible partition. -/
def QNeg : Prop := ¬ QPos

/-! ## Basic lemmas on subcube partitions
Including `regular`, a q-ary version of [FHK+, Lemma 2.16]. -/

namespace SubcubeFour

open Subcube

variable {q n : ℕ}

theorem mem_pts_iff (s : Cube q n) (x : Fin n → Fin q) :
    x ∈ s.pts ↔ ∀ i, s i = none ∨ s i = some (x i) := Iff.rfl

theorem update_mem_of_none {s : Cube q n} {x : Fin n → Fin q} {i : Fin n}
    (hs : s i = none) (hx : x ∈ s.pts) (b : Fin q) : Function.update x i b ∈ s.pts := by
  rw [mem_pts_iff] at hx ⊢
  intro j
  by_cases h : j = i
  · subst h; exact Or.inl hs
  · rw [Function.update_of_ne h]; exact hx j

theorem val_of_some {s : Cube q n} {x : Fin n → Fin q} {i : Fin n} {c : Fin q}
    (hs : s i = some c) (hx : x ∈ s.pts) : x i = c := by
  rw [mem_pts_iff] at hx
  rcases hx i with h | h
  · rw [hs] at h; exact absurd h (Option.some_ne_none c)
  · rw [hs] at h; exact (Option.some.inj h).symm

theorem eq_of_mem_mem {F : Finset (Cube q n)} (hP : IsPartition F) {s t : Cube q n}
    (hs : s ∈ F) (ht : t ∈ F) {x : Fin n → Fin q} (hxs : x ∈ s.pts) (hxt : x ∈ t.pts) :
    s = t := by
  by_contra h
  exact Set.disjoint_left.mp (hP.1 s hs t ht h) hxs hxt

/-- A point of a subcube (free coordinates filled with `d`). -/
def pt (s : Cube q n) (d : Fin q) : Fin n → Fin q := fun j => (s j).getD d

theorem pt_mem (s : Cube q n) (d : Fin q) : pt s d ∈ s.pts := by
  rw [mem_pts_iff]
  intro j
  show s j = none ∨ s j = some ((s j).getD d)
  cases s j with
  | none => exact Or.inl rfl
  | some v => exact Or.inr rfl

/-- If `s ∋ x` and `s` fixes coordinate `i`, then the part covering the point obtained from `x` by
changing coordinate `i` to `b` fixes coordinate `i` to `b`. -/
theorem cover_update_some {F : Finset (Cube q n)} (hP : IsPartition F) {s : Cube q n}
    (hs : s ∈ F) {i : Fin n} {c : Fin q} (hsi : s i = some c) {x : Fin n → Fin q}
    (hx : x ∈ s.pts) {t : Cube q n} (ht : t ∈ F) (b : Fin q)
    (hy : Function.update x i b ∈ t.pts) : t i = some b := by
  rcases (mem_pts_iff _ _).1 hy i with h | h
  · exfalso
    have h1 := update_mem_of_none h hy c
    have hxc : x i = c := val_of_some hsi hx
    have h2 : Function.update (Function.update x i b) i c = x := by
      rw [Function.update_idem, ← hxc, Function.update_eq_self]
    rw [h2] at h1
    have h3 := eq_of_mem_mem hP hs ht hx h1
    rw [h3, h] at hsi
    exact Option.some_ne_none c hsi.symm
  · rw [h]; simp

/-- In a tight partition, every value `b` of every coordinate `i` is fixed by some part. -/
theorem exists_some {F : Finset (Cube q n)} (hP : IsPartition F) (hT : Tight F) (i : Fin n)
    (b : Fin q) : ∃ t ∈ F, t i = some b := by
  obtain ⟨s, hs, hsi⟩ := hT i
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hsi
  obtain ⟨t, ht, hyt⟩ := hP.2 (Function.update (pt s c) i b)
  exact ⟨t, ht, cover_update_some hP hs hc (pt_mem s c) ht b hyt⟩

/-- If `s` is the only part fixing coordinate `i` to `b`, then the union of the parts fixing
coordinate `i` to `c` is the subcube obtained from `s` by changing coordinate `i` to `c`. -/
theorem claim1 {F : Finset (Cube q n)} (hP : IsPartition F) {s : Cube q n} (hs : s ∈ F)
    {i : Fin n} {b : Fin q} (hsi : s i = some b) (huniq : ∀ t ∈ F, t i = some b → t = s)
    (c : Fin q) (y : Fin n → Fin q) :
    y ∈ Cube.pts (Function.update s i (some c)) ↔ ∃ t ∈ F, t i = some c ∧ y ∈ t.pts := by
  constructor
  · intro hy
    have hyc : y i = c := val_of_some (by simp) hy
    have hx : Function.update y i b ∈ s.pts := by
      rw [mem_pts_iff] at hy ⊢
      intro j
      by_cases hj : j = i
      · subst hj; right; rw [hsi]; simp
      · have := hy j
        rw [Function.update_of_ne hj] at this
        rw [Function.update_of_ne hj]; exact this
    obtain ⟨t, ht, hyt⟩ := hP.2 y
    have hy' : Function.update (Function.update y i b) i c = y := by
      rw [Function.update_idem, ← hyc, Function.update_eq_self]
    refine ⟨t, ht, ?_, hyt⟩
    exact cover_update_some hP hs hsi hx ht c (by rw [hy']; exact hyt)
  · rintro ⟨t, ht, hti, hyt⟩
    obtain ⟨t', ht', hxt'⟩ := hP.2 (Function.update y i b)
    have h1 : t' i = some b := cover_update_some hP ht hti hyt ht' b hxt'
    have h2 := huniq t' ht' h1
    rw [h2] at hxt'
    have hyc : y i = c := val_of_some hti hyt
    rw [mem_pts_iff] at hxt' ⊢
    intro j
    by_cases hj : j = i
    · subst hj; right; rw [hyc]; simp
    · have := hxt' j
      rw [Function.update_of_ne hj] at this
      rw [Function.update_of_ne hj]
      exact this

theorem claimH {F : Finset (Cube q n)} (hP : IsPartition F) {s : Cube q n} (hs : s ∈ F)
    {i : Fin n} {b : Fin q} (hsi : s i = some b) (huniq : ∀ t ∈ F, t i = some b → t = s)
    (y : Fin n → Fin q) :
    y ∈ Cube.pts (Function.update s i none) ↔ ∃ t ∈ F, t i ≠ none ∧ y ∈ t.pts := by
  constructor
  · intro hy
    have hy2 : y ∈ Cube.pts (Function.update s i (some (y i))) := by
      rw [mem_pts_iff] at hy ⊢
      intro j
      by_cases hj : j = i
      · subst hj; right; simp
      · have := hy j
        rw [Function.update_of_ne hj] at this
        rw [Function.update_of_ne hj]; exact this
    obtain ⟨t, ht, hti, hyt⟩ := (claim1 hP hs hsi huniq (y i) y).1 hy2
    exact ⟨t, ht, by rw [hti]; exact Option.some_ne_none _, hyt⟩
  · rintro ⟨t, ht, hti, hyt⟩
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hti
    have h := (claim1 hP hs hsi huniq c y).2 ⟨t, ht, hc, hyt⟩
    rw [mem_pts_iff] at h ⊢
    intro j
    by_cases hj : j = i
    · subst hj; left; simp
    · have := h j
      rw [Function.update_of_ne hj] at this
      rw [Function.update_of_ne hj]; exact this

theorem regular_aux {F : Finset (Cube q n)} (hq : 2 ≤ q) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) {i j : Fin n} (hij : j ≠ i) {s : Cube q n}
    (hs : s ∈ F) {b : Fin q} (hsi : s i = some b) (huniq : ∀ t ∈ F, t i = some b → t = s) :
    False := by
  obtain ⟨c0, hc0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) b
  obtain ⟨t0, ht0, ht0i⟩ := exists_some hP hT i c0
  -- Step 1: every part fixes coordinate i
  have hall : ∀ t ∈ F, t i ≠ none := by
    by_contra hcon
    apply hR
    refine ⟨F.filter (fun t => t i ≠ none), Finset.filter_subset _ _, ?_, ?_,
      Function.update s i none, ?_⟩
    · refine Finset.one_lt_card.2 ⟨s, ?_, t0, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨hs, by rw [hsi]; exact Option.some_ne_none _⟩
      · exact Finset.mem_filter.2 ⟨ht0, by rw [ht0i]; exact Option.some_ne_none _⟩
      · intro h; rw [h, ht0i] at hsi; exact hc0 (Option.some.inj hsi)
    · apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      apply hcon
      intro t ht
      rw [← heq] at ht
      exact (Finset.mem_filter.1 ht).2
    · apply Set.ext; intro y
      rw [claimH hP hs hsi huniq y]
      constructor
      · rintro ⟨t, ht, hti, hyt⟩
        exact Set.mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, hti⟩, hyt⟩
      · intro hy
        obtain ⟨t, htG, hyt⟩ := Set.mem_iUnion₂.1 hy
        exact ⟨t, (Finset.mem_filter.1 htG).1, (Finset.mem_filter.1 htG).2, hyt⟩
  -- Step 2: each value of coordinate i is fixed by exactly one part
  have hsing : ∀ c, ∀ t ∈ F, ∀ t' ∈ F, t i = some c → t' i = some c → t = t' := by
    intro c t ht t' ht' hti hti'
    by_cases hcb : c = b
    · subst hcb; rw [huniq t ht hti, huniq t' ht' hti']
    · by_contra hne
      apply hR
      refine ⟨F.filter (fun u => u i = some c), Finset.filter_subset _ _, ?_, ?_,
        Function.update s i (some c), ?_⟩
      · exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨ht, hti⟩, t',
          Finset.mem_filter.2 ⟨ht', hti'⟩, hne⟩
      · apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have hsF : s ∈ F.filter (fun u => u i = some c) := by rw [heq]; exact hs
        rw [(Finset.mem_filter.1 hsF).2] at hsi
        exact hcb (Option.some.inj hsi)
      · apply Set.ext; intro y
        rw [claim1 hP hs hsi huniq c y]
        constructor
        · rintro ⟨u, hu, hui, hyu⟩
          exact Set.mem_iUnion₂.2 ⟨u, Finset.mem_filter.2 ⟨hu, hui⟩, hyu⟩
        · intro hy
          obtain ⟨u, huG, hyu⟩ := Set.mem_iUnion₂.1 hy
          exact ⟨u, (Finset.mem_filter.1 huG).1, (Finset.mem_filter.1 huG).2, hyu⟩
  -- Step 3: contradiction at coordinate j
  cases hsj : s j with
  | some e =>
    obtain ⟨e', he'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) e
    obtain ⟨t, ht, hzt⟩ := hP.2 (Function.update (pt s e) j e')
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hall t ht)
    have h := (claim1 hP hs hsi huniq c _).2 ⟨t, ht, hc, hzt⟩
    have h2 := val_of_some (i := j) (c := e) (by rw [Function.update_of_ne hij]; exact hsj) h
    simp at h2
    exact he' h2
  | none =>
    obtain ⟨t, ht, htj⟩ := hT j
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 htj
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hall t ht)
    obtain ⟨e', he'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) e
    have h1 := (claim1 hP hs hsi huniq c (pt t e)).2 ⟨t, ht, hc, pt_mem t e⟩
    have h2 := update_mem_of_none (i := j) (by rw [Function.update_of_ne hij]; exact hsj) h1 e'
    obtain ⟨u, hu, hui, hxu⟩ := (claim1 hP hs hsi huniq c _).1 h2
    have h3 := hsing c u hu t ht hui hc
    rw [h3] at hxu
    have h4 := val_of_some he hxu
    simp at h4
    exact he' h4

/-- q-ary regularity (a q-ary version of [FHK+, Lemma 2.16]): if n ≥ 2 (there is another
coordinate j), then in a tight irreducible partition every value b of every coordinate i is fixed by
at least two parts. -/
theorem regular {F : Finset (Cube q n)} (hq : 2 ≤ q) (hP : IsPartition F) (hR : ¬ Reducible F)
    (hT : Tight F) (i j : Fin n) (hij : j ≠ i) (b : Fin q) :
    ∃ s ∈ F, ∃ t ∈ F, s ≠ t ∧ s i = some b ∧ t i = some b := by
  obtain ⟨s, hs, hsi⟩ := exists_some hP hT i b
  by_contra hcon
  have huniq : ∀ t ∈ F, t i = some b → t = s := by
    intro t ht hti
    by_contra hne
    exact hcon ⟨t, ht, s, hs, hne, hti, hsi⟩
  exact regular_aux hq hP hR hT hij hs hsi huniq

/-- In a tight irreducible partition (n ≥ 2), every coordinate i is free in some part. -/
theorem exists_none {F : Finset (Cube q n)} (hq : 2 ≤ q) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) (i j : Fin n) (hij : j ≠ i) : ∃ s ∈ F, s i = none := by
  by_contra hcon
  have hall : ∀ t ∈ F, t i ≠ none := fun t ht h => hcon ⟨t, ht, h⟩
  obtain ⟨s, hs, t, ht, hne, hsi, hti⟩ := regular hq hP hR hT i j hij (⟨0, by omega⟩ : Fin q)
  obtain ⟨c, hc⟩ :=
    Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) (⟨0, by omega⟩ : Fin q)
  obtain ⟨u, hu, hui⟩ := exists_some hP hT i c
  apply hR
  refine ⟨F.filter (fun v => v i = some ⟨0, by omega⟩), Finset.filter_subset _ _, ?_, ?_,
    Function.update (fun _ => none) i (some ⟨0, by omega⟩), ?_⟩
  · exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, hsi⟩, t,
      Finset.mem_filter.2 ⟨ht, hti⟩, hne⟩
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have huF : u ∈ F.filter (fun v => v i = some ⟨0, by omega⟩) := by rw [heq]; exact hu
    rw [(Finset.mem_filter.1 huF).2] at hui
    exact hc (Option.some.inj hui).symm
  · apply Set.ext; intro y
    constructor
    · intro hy
      have hsi0 : (Function.update (fun _ => none) i (some (⟨0, by omega⟩ : Fin q)) : Cube q n) i
          = some ⟨0, by omega⟩ := by simp
      have hy0 := val_of_some hsi0 hy
      obtain ⟨v, hv, hyv⟩ := hP.2 y
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hall v hv)
      have hyd := val_of_some hd hyv
      refine Set.mem_iUnion₂.2 ⟨v, Finset.mem_filter.2 ⟨hv, ?_⟩, hyv⟩
      rw [hd, ← hyd, hy0]
    · intro hy
      obtain ⟨v, hvG, hyv⟩ := Set.mem_iUnion₂.1 hy
      have hy0 := val_of_some (Finset.mem_filter.1 hvG).2 hyv
      rw [mem_pts_iff]
      intro k
      by_cases hk : k = i
      · subst hk; right; rw [hy0]; simp
      · left; rw [Function.update_of_ne hk]

end SubcubeFour

/-! ## Volume counting -/

namespace SubcubeFour.Volume

open Subcube SubcubeFour Finset

variable {q n : ℕ}

/-- The finite set of points of a subcube. -/
def box (s : Cube q n) : Finset (Fin n → Fin q) :=
  Fintype.piFinset (fun i => (s i).elim Finset.univ (fun b => {b}))

theorem mem_box {s : Cube q n} {x : Fin n → Fin q} : x ∈ box s ↔ x ∈ s.pts := by
  simp only [box, Fintype.mem_piFinset, Cube.pts, Set.mem_ofPred_eq]
  apply forall_congr'
  intro i
  cases s i with
  | none => simp
  | some b => simp [eq_comm]

/-- The number of free coordinates (the dimension of a subcube). -/
def nstar (s : Cube q n) : ℕ := (univ.filter (fun i => s i = none)).card

theorem card_box (s : Cube q n) : (box s).card = q ^ nstar s := by
  rw [box, Fintype.card_piFinset]
  have h : ∀ i, ((s i).elim Finset.univ (fun b => {b}) : Finset (Fin q)).card
      = if s i = none then q else 1 := by
    intro i
    cases s i with
    | none => simp
    | some b => simp
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_ite]
  simp [nstar]

/-- For a partition, the numbers of points of the parts sum to `q ^ n`. -/
theorem sum_card_box {F : Finset (Cube q n)} (hP : IsPartition F) :
    ∑ s ∈ F, (box s).card = q ^ n := by
  classical
  have hU : F.biUnion box = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨s, hs, hx⟩ := hP.2 x
    exact Finset.mem_biUnion.2 ⟨s, hs, mem_box.2 hx⟩
  have hD : (F : Set (Cube q n)).PairwiseDisjoint box := by
    intro s hs t ht hst
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxs hxt
    exact Set.disjoint_left.mp (hP.1 s hs t ht hst) (mem_box.1 hxs) (mem_box.1 hxt)
  rw [← Finset.card_biUnion hD, hU, Finset.card_univ]
  simp

theorem sum_pow_nstar {F : Finset (Cube q n)} (hP : IsPartition F) :
    ∑ s ∈ F, q ^ nstar s = q ^ n := by
  rw [← sum_card_box hP]
  exact Finset.sum_congr rfl (fun s _ => (card_box s).symm)

/-- If `s` is free at every coordinate other than `i`, `s i = some b`, and `t i = none` or
`t i = some b`, then `s` and `t` have a common point. -/
theorem meets_of_star3 {s t : Cube q n} {i : Fin n} {b : Fin q} (hsi : s i = some b)
    (hs : ∀ j, j ≠ i → s j = none) (ht : t i = none ∨ t i = some b) :
    Function.update (pt t b) i b ∈ s.pts ∧ Function.update (pt t b) i b ∈ t.pts := by
  constructor
  · rw [mem_pts_iff]
    intro j
    by_cases hj : j = i
    · subst hj; right; simp [hsi]
    · left; exact hs j hj
  · rw [mem_pts_iff]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact ht
    · rw [Function.update_of_ne hj]
      exact (mem_pts_iff _ _).1 (pt_mem t b) j

/-- In a tight irreducible partition with n = 4, every part has at most two free coordinates
(dimension at most 2). -/
theorem nstar_le_two {F : Finset (Cube q 4)} (hq : 2 ≤ q) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) {s : Cube q 4} (hs : s ∈ F) : nstar s ≤ 2 := by
  classical
  by_contra hcon
  replace hcon := Nat.lt_of_not_le hcon
  have hfix : (univ.filter (fun i => s i ≠ none)).card ≤ 1 := by
    show (univ.filter (fun i => ¬ s i = none)).card ≤ 1
    have h := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin 4))) (fun i => s i = none)
    simp only [card_univ, Fintype.card_fin] at h
    unfold nstar at hcon
    omega
  rcases Nat.lt_or_ge (univ.filter (fun i => s i ≠ none)).card 1 with h0 | h1
  · -- all coordinates free
    have hall : ∀ j, s j = none := by
      intro j
      by_contra hj
      have hmem : j ∈ univ.filter (fun i => s i ≠ none) := by simp [hj]
      have := Finset.card_pos.2 ⟨j, hmem⟩
      omega
    obtain ⟨t, ht, ht0⟩ := hT 0
    have hts : t ≠ s := by
      rintro rfl
      exact ht0 (hall 0)
    have hmem : pt t (⟨0, by omega⟩ : Fin q) ∈ s.pts := by
      rw [mem_pts_iff]; intro j; left; exact hall j
    exact hts (eq_of_mem_mem hP ht hs (pt_mem t _) hmem)
  · -- exactly one coordinate i fixed
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (le_antisymm hfix h1)
    have hsi : s i ≠ none := by
      have hmem : i ∈ univ.filter (fun j => s j ≠ none) := by
        rw [hi]; exact Finset.mem_singleton_self i
      simpa using hmem
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hsi
    have hs' : ∀ j, j ≠ i → s j = none := by
      intro j hj
      by_contra hne
      have hmem : j ∈ univ.filter (fun k => s k ≠ none) := by simp [hne]
      rw [hi, Finset.mem_singleton] at hmem
      exact hj hmem
    have hother : ∀ t ∈ F, t ≠ s → ∃ c, c ≠ b ∧ t i = some c := by
      intro t ht hts
      by_cases h : t i = none ∨ t i = some b
      · exfalso
        obtain ⟨h1, h2⟩ := meets_of_star3 hb hs' h
        exact hts (eq_of_mem_mem hP ht hs h2 h1)
      · have h1 : t i ≠ none := fun h' => h (Or.inl h')
        have h2 : t i ≠ some b := fun h' => h (Or.inr h')
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h1
        refine ⟨c, ?_, hc⟩
        rintro rfl
        exact h2 hc
    obtain ⟨c, hcb⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) b
    obtain ⟨j, hji⟩ : ∃ j : Fin 4, j ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, fun h' => h h'.symm⟩
    obtain ⟨u, hu, v, hv, huv, hui, hvi⟩ := regular hq hP hR hT i j hji c
    apply hR
    refine ⟨F.filter (fun t => t i = some c), Finset.filter_subset _ _, ?_, ?_,
      Function.update (fun _ => none) i (some c), ?_⟩
    · exact Finset.one_lt_card.2 ⟨u, Finset.mem_filter.2 ⟨hu, hui⟩, v,
        Finset.mem_filter.2 ⟨hv, hvi⟩, huv⟩
    · apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hsF : s ∈ F.filter (fun t => t i = some c) := by rw [heq]; exact hs
      rw [(Finset.mem_filter.1 hsF).2] at hb
      exact hcb (Option.some.inj hb)
    · apply Set.ext
      intro y
      constructor
      · intro hy
        have hyc : y i = c := val_of_some (by simp) hy
        obtain ⟨t, ht, hyt⟩ := hP.2 y
        have hts : t ≠ s := by
          rintro rfl
          exact hcb (hyc.symm.trans (val_of_some hb hyt))
        obtain ⟨d, _, hd⟩ := hother t ht hts
        have hyd := val_of_some hd hyt
        refine Set.mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, hyt⟩
        rw [hd, ← hyd, hyc]
      · intro hy
        obtain ⟨t, htG, hyt⟩ := Set.mem_iUnion₂.1 hy
        have hyc := val_of_some (Finset.mem_filter.1 htG).2 hyt
        rw [mem_pts_iff]
        intro k
        by_cases hk : k = i
        · subst hk; right; simp [hyc]
        · left; rw [Function.update_of_ne hk]

/-- The number `a_d` of parts of dimension `d`. -/
def cnt (F : Finset (Cube q n)) (d : ℕ) : ℕ := (F.filter (fun s => nstar s = d)).card

theorem sum_split {F : Finset (Cube q 4)} (hF : ∀ s ∈ F, nstar s ≤ 2) (f : ℕ → ℕ) :
    ∑ s ∈ F, f (nstar s) = cnt F 0 * f 0 + cnt F 1 * f 1 + cnt F 2 * f 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to' (g := nstar) (t := Finset.range 3)
    (fun s hs => Finset.mem_range.2 (by have := hF s hs; omega)) f]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_const,
    smul_eq_mul, cnt]

/-- Volume identity: a_0 + q a_1 + q² a_2 = q⁴. -/
theorem vol_eq {F : Finset (Cube q 4)} (hP : IsPartition F) (hF : ∀ s ∈ F, nstar s ≤ 2) :
    cnt F 0 + q * cnt F 1 + q ^ 2 * cnt F 2 = q ^ 4 := by
  have h := sum_pow_nstar hP
  rw [sum_split hF (fun d => q ^ d)] at h
  simp only [pow_zero, pow_one, mul_one] at h
  linarith

theorem card_eq {F : Finset (Cube q 4)} (hF : ∀ s ∈ F, nstar s ≤ 2) :
    F.card = cnt F 0 + cnt F 1 + cnt F 2 := by
  have h := sum_split hF (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

end SubcubeFour.Volume

open SubcubeFour.Volume

/-- Partial result: a tight irreducible subcube partition with n = 4 has at least q² parts. -/
theorem sq_le_card (q : ℕ) (hq : 2 ≤ q) (F : Finset (Cube q 4)) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) : q ^ 2 ≤ F.card := by
  have h1 := sum_pow_nstar hP
  have h2 : ∑ s ∈ F, q ^ nstar s ≤ ∑ s ∈ F, q ^ 2 :=
    Finset.sum_le_sum fun s hs => Nat.pow_le_pow_right (by omega) (nstar_le_two hq hP hR hT hs)
  rw [h1, Finset.sum_const, smul_eq_mul] at h2
  have hq2 : 0 < q ^ 2 := by positivity
  have h3 : q ^ 2 * q ^ 2 ≤ F.card * q ^ 2 := by
    have : q ^ 2 * q ^ 2 = q ^ 4 := by ring
    rw [this]; exact h2
  exact Nat.le_of_mul_le_mul_right h3 hq2

/-- Reformulation: for a tight irreducible partition F with n = 4,
`3q(q−1)+1 ≤ |F|` ⟺ `q·a_2 ≤ a_0 + q(q−1)²` (a_d is the number of parts of dimension d). -/
theorem bound_iff (q : ℕ) (hq : 2 ≤ q) (F : Finset (Cube q 4)) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) :
    3 * q * (q - 1) + 1 ≤ F.card ↔ q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  have hF : ∀ s ∈ F, nstar s ≤ 2 := fun s hs => nstar_le_two hq hP hR hT hs
  have hV := vol_eq hP hF
  have hC := card_eq hF
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  simp only [Nat.add_sub_cancel]
  rw [hC]
  have hV' : (cnt F 0 : ℤ) + (p + 1) * cnt F 1 + (p + 1) ^ 2 * cnt F 2 = (p + 1) ^ 4 := by
    exact_mod_cast hV
  have key : ((p : ℤ) + 1) * (((cnt F 0 : ℤ) + cnt F 1 + cnt F 2) - (3 * (p + 1) * p + 1))
      = - (p : ℤ) * (((p : ℤ) + 1) * cnt F 2 - cnt F 0 - ((p : ℤ) + 1) * p ^ 2) := by
    linear_combination hV'
  constructor
  · intro h
    have h' : (3 * ((p : ℤ) + 1) * p + 1) ≤ (cnt F 0 : ℤ) + cnt F 1 + cnt F 2 := by
      exact_mod_cast h
    have h0 : (0 : ℤ) ≤ ((p : ℤ) + 1) * (((cnt F 0 : ℤ) + cnt F 1 + cnt F 2) - (3 * (p + 1) * p + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    have h4 : ((p : ℤ) + 1) * cnt F 2 ≤ cnt F 0 + ((p : ℤ) + 1) * p ^ 2 := by
      nlinarith
    exact_mod_cast h4
  · intro h
    have h' : ((p : ℤ) + 1) * cnt F 2 ≤ cnt F 0 + ((p : ℤ) + 1) * p ^ 2 := by exact_mod_cast h
    have h0 : (0 : ℤ) ≤ - (p : ℤ) * (((p : ℤ) + 1) * cnt F 2 - cnt F 0 - ((p : ℤ) + 1) * p ^ 2) := by
      nlinarith
    have h4 : (3 * ((p : ℤ) + 1) * p + 1) ≤ (cnt F 0 : ℤ) + cnt F 1 + cnt F 2 := by
      nlinarith
    exact_mod_cast h4

/-- `QPos` is equivalent to the inequality `q·a_2 ≤ a_0 + q(q−1)²` between the number a_2 of
2-dimensional parts and the number a_0 of points. -/
theorem QPos_iff : QPos ↔ ∀ q : ℕ, 2 ≤ q → ∀ F : Finset (Cube q 4), IsPartition F →
    ¬ Reducible F → Tight F → q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  constructor
  · intro h q hq F hP hR hT
    exact (bound_iff q hq F hP hR hT).1 (h q hq F hP hR hT)
  · intro h q hq F hP hR hT
    exact (bound_iff q hq F hP hR hT).2 (h q hq F hP hR hT)

#print axioms sq_le_card
#print axioms bound_iff
#print axioms QPos_iff

/-!
## Structure lemmas

- `conflict`: two distinct parts of a partition have a coordinate that both fix, to different values.
- `share_fixed`: hence two distinct parts have a common fixed coordinate (the fixed pairs of the
  2-dimensional parts form an intersecting family).
- `share_other_fixed`: two distinct parts fixing coordinate i to the same value have another common
  fixed coordinate (two 2-dimensional parts with n = 4 then fix the same pair).
- `pts_injective`: for q ≥ 2 a subcube is determined by its set of points.
- `closed_subcube`: if every part meeting a subcube c is contained in c, and some part is not, then
  c ∈ F.
- `slice_planes_le`: at most q − 1 parts fix coordinate i to a, fix coordinate j, and leave the
  other coordinates free.
- `fiber_reducible`: if the q subcubes obtained from a subcube c by fixing coordinate i to each value
  are all parts of F (and F has other parts), then F is reducible.
- `star_or_triangle`: for n = 4, the parts fixing exactly two coordinates have a common fixed
  coordinate (star) or a common free coordinate (triangle).
-/

namespace SubcubeFour.Structure

open Subcube

variable {q n : ℕ}

theorem conflict (hq : 0 < q) {F : Finset (Cube q n)} (hP : IsPartition F) {s t : Cube q n}
    (hs : s ∈ F) (ht : t ∈ F) (hne : s ≠ t) :
    ∃ i b c, s i = some b ∧ t i = some c ∧ b ≠ c := by
  by_contra h
  have h' : ∀ i b c, s i = some b → t i = some c → b = c := by
    intro i b c hb hc
    by_contra hbc
    exact h ⟨i, b, c, hb, hc, hbc⟩
  let x : Fin n → Fin q := fun i => (s i).elim ((t i).getD ⟨0, hq⟩) id
  have hxs : x ∈ s.pts := by
    show ∀ i, s i = none ∨ s i = some (x i)
    intro i
    cases hsi : s i with
    | none => exact Or.inl rfl
    | some b =>
      right
      simp [x, hsi]
  have hxt : x ∈ t.pts := by
    show ∀ i, t i = none ∨ t i = some (x i)
    intro i
    cases hti : t i with
    | none => exact Or.inl rfl
    | some c =>
      right
      cases hsi : s i with
      | none => simp [x, hsi, hti]
      | some b =>
        have hbc : b = c := h' i b c hsi hti
        simp [x, hsi, hbc]
  exact (Set.disjoint_left.mp (hP.1 s hs t ht hne)) hxs hxt

theorem share_fixed (hq : 0 < q) {F : Finset (Cube q n)} (hP : IsPartition F) {s t : Cube q n}
    (hs : s ∈ F) (ht : t ∈ F) (hne : s ≠ t) :
    ∃ i, s i ≠ none ∧ t i ≠ none := by
  obtain ⟨i, b, c, hb, hc, -⟩ := conflict hq hP hs ht hne
  exact ⟨i, by simp [hb], by simp [hc]⟩

theorem share_other_fixed (hq : 0 < q) {F : Finset (Cube q n)} (hP : IsPartition F)
    {s t : Cube q n} (hs : s ∈ F) (ht : t ∈ F) (hne : s ≠ t) {i : Fin n} {a : Fin q}
    (hsi : s i = some a) (hti : t i = some a) :
    ∃ j, j ≠ i ∧ s j ≠ none ∧ t j ≠ none := by
  obtain ⟨j, b, c, hb, hc, hbc⟩ := conflict hq hP hs ht hne
  refine ⟨j, ?_, by simp [hb], by simp [hc]⟩
  rintro rfl
  rw [hsi] at hb
  rw [hti] at hc
  cases hb
  cases hc
  exact hbc rfl

theorem mem_pts {s : Cube q n} {x : Fin n → Fin q} :
    x ∈ s.pts ↔ ∀ i, s i = none ∨ s i = some (x i) := Iff.rfl

/-- Basic use of irreducibility: if the q subcubes obtained from a subcube c (with coordinate i
free) by fixing coordinate i to each value b are all parts of F, and F has other parts, then F is
reducible. -/
theorem fiber_reducible (hq : 2 ≤ q) {F : Finset (Cube q n)} (hR : ¬ Reducible F)
    (c : Cube q n) (i : Fin n) (hci : c i = none)
    (hall : ∀ b : Fin q, Function.update c i (some b) ∈ F)
    (hne : ∃ t ∈ F, ∀ b : Fin q, t ≠ Function.update c i (some b)) : False := by
  classical
  set g : Fin q → Cube q n := fun b => Function.update c i (some b) with hg
  have hinj : Function.Injective g := by
    intro b b' h
    have := congrFun h i
    simp [g] at this
    exact this
  set G := (Finset.univ : Finset (Fin q)).image g with hG
  have hGcard : G.card = q := by
    rw [hG, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hGF : G ⊆ F := by
    intro s hs
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
    exact hall b
  apply hR
  refine ⟨G, hGF, by omega, ?_, c, ?_⟩
  · obtain ⟨t, ht, htne⟩ := hne
    have htG : t ∉ G := by
      intro htG
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp htG
      exact htne b hb.symm
    exact Finset.card_lt_card ⟨hGF, fun h => htG (h ht)⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨g (x i), Finset.mem_image.mpr ⟨x i, Finset.mem_univ _, rfl⟩, ?_⟩
      refine mem_pts.mpr fun k => ?_
      by_cases hki : k = i
      · subst hki
        right
        simp [g]
      · have := (mem_pts.mp hx) k
        simpa [g, Function.update_of_ne hki] using this
    · rintro ⟨s, hs, hx⟩
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hs
      refine mem_pts.mpr fun k => ?_
      by_cases hki : k = i
      · subst hki
        left
        exact hci
      · have := (mem_pts.mp hx) k
        simpa [g, Function.update_of_ne hki] using this

/-- For q ≥ 1 a subcube is nonempty. -/
theorem pts_nonempty (hq : 0 < q) (c : Cube q n) : c.pts.Nonempty := by
  refine ⟨fun i => (c i).getD ⟨0, hq⟩, mem_pts.mpr fun i => ?_⟩
  cases h : c i with
  | none => exact Or.inl rfl
  | some b => exact Or.inr (by simp)

/-- For q ≥ 2 a subcube is determined by its set of points. -/
theorem pts_injective (hq : 2 ≤ q) {s c : Cube q n} (h : s.pts = c.pts) : s = c := by
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  have hq0 : 0 < q := by omega
  have hpt : ∀ (d : Cube q n) (i : Fin n) (b : Fin q), ∃ x ∈ d.pts, x i = (d i).getD b := by
    intro d i b
    refine ⟨fun j => if j = i then (d i).getD b else (d j).getD ⟨0, hq0⟩,
      mem_pts.mpr fun j => ?_, by simp⟩
    by_cases hj : j = i
    · subst hj
      cases h' : d j with
      | none => exact Or.inl rfl
      | some a => exact Or.inr (by simp)
    · cases h' : d j with
      | none => exact Or.inl rfl
      | some a => exact Or.inr (by simp [hj])
  funext i
  cases hs : s i with
  | none =>
    cases hc : c i with
    | none => rfl
    | some b =>
      obtain ⟨b', hb'⟩ := exists_ne b
      obtain ⟨x, hx, hxi⟩ := hpt s i b'
      simp [hs] at hxi
      have hx' : x ∈ c.pts := by rw [← h]; exact hx
      rcases (mem_pts.mp hx') i with h1 | h1
      · rw [hc] at h1; exact absurd h1 (by simp)
      · rw [hc, hxi] at h1
        exact absurd (Option.some.inj h1).symm hb'
  | some a =>
    cases hc : c i with
    | none =>
      obtain ⟨a', ha'⟩ := exists_ne a
      obtain ⟨x, hx, hxi⟩ := hpt c i a'
      simp [hc] at hxi
      have hx' : x ∈ s.pts := by rw [h]; exact hx
      rcases (mem_pts.mp hx') i with h1 | h1
      · rw [hs] at h1; exact absurd h1 (by simp)
      · rw [hs, hxi] at h1
        exact absurd (Option.some.inj h1).symm ha'
    | some b =>
      obtain ⟨x, hx, hxi⟩ := hpt s i a
      simp [hs] at hxi
      have hx' : x ∈ c.pts := by rw [← h]; exact hx
      rcases (mem_pts.mp hx') i with h1 | h1
      · rw [hc] at h1; exact absurd h1 (by simp)
      · rw [hc, hxi] at h1
        exact h1.symm

/-- Closed subcubes: if every part of F meeting a subcube c is contained in c, and some part is
not contained in c, then c itself is a part of F (otherwise F is reducible). -/
theorem closed_subcube (hq : 2 ≤ q) {F : Finset (Cube q n)} (hP : IsPartition F)
    (hR : ¬ Reducible F) (c : Cube q n)
    (hcl : ∀ s ∈ F, (s.pts ∩ c.pts).Nonempty → s.pts ⊆ c.pts)
    (hout : ∃ t ∈ F, ¬ t.pts ⊆ c.pts) : c ∈ F := by
  classical
  set G := F.filter (fun s => s.pts ⊆ c.pts) with hG
  have hGF : G ⊆ F := Finset.filter_subset _ _
  have hunion : c.pts = ⋃ s ∈ G, s.pts := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := hP.2 x
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hcl s hs ⟨x, hxs, hx⟩⟩, hxs⟩
    · rintro ⟨s, hs, hxs⟩
      exact (Finset.mem_filter.mp hs).2 hxs
  have hlt : G.card < F.card := by
    obtain ⟨t, ht, htc⟩ := hout
    refine Finset.card_lt_card ⟨hGF, fun h => htc ?_⟩
    exact (Finset.mem_filter.mp (h ht)).2
  have hle : G.card ≤ 1 := by
    by_contra h
    exact hR ⟨G, hGF, by omega, hlt, c, hunion⟩
  obtain ⟨x, hx⟩ := pts_nonempty (by omega) c
  obtain ⟨s, hsG, hxs⟩ : ∃ s ∈ G, x ∈ s.pts := by
    rw [hunion] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, hxs⟩
  have hGs : G = {s} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hsG, fun t ht => ?_⟩
    exact Finset.card_le_one.mp hle t ht s hsG
  have hcs : c.pts = s.pts := by
    rw [hunion, hGs]
    simp
  have hsc : s = c := pts_injective hq hcs.symm
  rw [← hsc]
  exact (Finset.mem_filter.mp hsG).1

/-- At most q − 1 parts fix coordinate i to a, fix coordinate j, and leave all other coordinates
free (q such parts would fill the slice {x_i = a}, contradicting irreducibility; as in the case n = 3
of FHK+). -/
theorem slice_planes_le (hq : 2 ≤ q) {F : Finset (Cube q n)} (hP : IsPartition F)
    (hR : ¬ Reducible F) (i j : Fin n) (a : Fin q) :
    (F.filter (fun s => s i = some a ∧ s j ≠ none ∧ ∀ k, k ≠ i → k ≠ j → s k = none)).card
      ≤ q - 1 := by
  classical
  set G := F.filter (fun s => s i = some a ∧ s j ≠ none ∧ ∀ k, k ≠ i → k ≠ j → s k = none)
    with hG
  by_contra hlt
  have hGq : q ≤ G.card := by omega
  have h0 : 0 < q := by omega
  let f : Cube q n → Fin q := fun s => (s j).getD ⟨0, h0⟩
  have hfs : ∀ s ∈ G, s j = some (f s) := by
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    cases h : s j with
    | none => exact absurd h hs'.2.1
    | some b => simp [f, h]
  have hinj : Set.InjOn f G := by
    intro s hs t ht hst
    have hs' := (Finset.mem_filter.mp hs).2
    have ht' := (Finset.mem_filter.mp ht).2
    funext k
    by_cases hki : k = i
    · rw [hki, hs'.1, ht'.1]
    · by_cases hkj : k = j
      · rw [hkj, hfs s hs, hfs t ht]
        exact congrArg some hst
      · rw [hs'.2.2 k hki hkj, ht'.2.2 k hki hkj]
  have himg : (G.image f).card = G.card := Finset.card_image_of_injOn hinj
  have hle : (G.image f).card ≤ q := by
    calc (G.image f).card ≤ Fintype.card (Fin q) := Finset.card_le_univ _
      _ = q := Fintype.card_fin q
  have hle' : G.card ≤ q := himg ▸ hle
  have huniv : G.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himg, Fintype.card_fin]
    omega
  have hall : ∀ b : Fin q, ∃ s ∈ G, s j = some b := by
    intro b
    have hb : b ∈ G.image f := by rw [huniv]; exact Finset.mem_univ b
    obtain ⟨s, hs, hsb⟩ := Finset.mem_image.mp hb
    exact ⟨s, hs, by rw [hfs s hs, hsb]⟩
  apply hR
  refine ⟨G, Finset.filter_subset _ _, by omega, ?_,
    fun k => if k = i then some a else none, ?_⟩
  · obtain ⟨a', ha'⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [Fintype.card_fin]; omega) a
    obtain ⟨t, ht, hxt⟩ := hP.2 (fun _ => a')
    have htG : t ∉ G := by
      intro htG
      have ht' := (Finset.mem_filter.mp htG).2
      rcases (mem_pts.mp hxt) i with h | h
      · rw [ht'.1] at h
        exact absurd h (by simp)
      · rw [ht'.1] at h
        exact ha' (Option.some.inj h).symm
    exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => htG (h ht)⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      have hxi : x i = a := by
        rcases (mem_pts.mp hx) i with h | h
        · simp at h
        · simp at h
          exact h.symm
      obtain ⟨s, hs, hsb⟩ := hall (x j)
      refine ⟨s, hs, ?_⟩
      have hs' := (Finset.mem_filter.mp hs).2
      refine mem_pts.mpr fun k => ?_
      by_cases hki : k = i
      · right
        rw [hki, hs'.1, hxi]
      · by_cases hkj : k = j
        · right
          rw [hkj]
          exact hsb
        · left
          exact hs'.2.2 k hki hkj
    · rintro ⟨s, hs, hx⟩
      have hs' := (Finset.mem_filter.mp hs).2
      refine mem_pts.mpr fun k => ?_
      by_cases hki : k = i
      · right
        rcases (mem_pts.mp hx) k with h | h
        · rw [hki, hs'.1] at h
          exact absurd h (by simp)
        · rw [hki, hs'.1] at h
          rw [hki]
          simp only [ite_true]
          exact h
      · left
        simp [hki]

/-- "Fixes exactly the two coordinates i ≠ j" (for n = 4: a 2-dimensional part). -/
def TwoFix (s : Cube q n) : Prop :=
  ∃ i j, i ≠ j ∧ s i ≠ none ∧ s j ≠ none ∧ ∀ k, k ≠ i → k ≠ j → s k = none

theorem fixed_eq_or {s : Cube q n} {i j x : Fin n} (hk : ∀ k, k ≠ i → k ≠ j → s k = none)
    (hx : s x ≠ none) : x = i ∨ x = j := by
  by_contra h
  simp only [not_or] at h
  exact hx (hk x h.1 h.2)

theorem share_fixed' (hq : 0 < q) {F : Finset (Cube q n)} (hP : IsPartition F) {s t : Cube q n}
    (hs : s ∈ F) (ht : t ∈ F) (hD : TwoFix s) :
    ∃ i, s i ≠ none ∧ t i ≠ none := by
  by_cases hst : s = t
  · subst hst
    obtain ⟨i, -, -, hi, -, -⟩ := hD
    exact ⟨i, hi, hi⟩
  · exact share_fixed hq hP hs ht hst

theorem three_in_two {α : Type*} {a b x y z : α} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hxy : x ≠ y) : z = x ∨ z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

theorem fourth : ∀ i j k : Fin 4, ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ k := by decide

/-- For n = 4, the parts fixing exactly two coordinates have a common fixed coordinate (star) or
a common free coordinate (triangle; then the remaining coordinates are free in all of them). -/
theorem star_or_triangle (hq : 0 < q) {F : Finset (Cube q 4)} (hP : IsPartition F) :
    (∃ c, ∀ s ∈ F, TwoFix s → s c ≠ none) ∨ (∃ k, ∀ s ∈ F, TwoFix s → s k = none) := by
  by_contra hcon
  have hA : ∀ c, ∃ s ∈ F, TwoFix s ∧ s c = none := by
    intro c
    by_contra h
    apply hcon
    left
    refine ⟨c, fun s hs hD hsc => h ⟨s, hs, hD, hsc⟩⟩
  have hB : ∀ k, ∃ s ∈ F, TwoFix s ∧ s k ≠ none := by
    intro k
    by_contra h
    apply hcon
    right
    refine ⟨k, fun s hs hD => ?_⟩
    by_contra hsk
    exact h ⟨s, hs, hD, hsk⟩
  obtain ⟨s, hs, hDs, -⟩ := hB 0
  obtain ⟨i, j, hij, hsi, hsj, hsk⟩ := hDs
  -- t: coordinate i is free
  obtain ⟨t, ht, hDt, hti⟩ := hA i
  obtain ⟨x, hsx, htx⟩ := share_fixed' hq hP hs ht ⟨i, j, hij, hsi, hsj, hsk⟩
  have htj : t j ≠ none := by
    rcases fixed_eq_or hsk hsx with rfl | rfl
    · exact absurd hti htx
    · exact htx
  obtain ⟨t1, t2, ht12, htt1, htt2, htk⟩ := hDt
  obtain ⟨k, hkj, htk', htkz⟩ : ∃ k, k ≠ j ∧ t k ≠ none ∧ ∀ z, z ≠ j → z ≠ k → t z = none := by
    rcases fixed_eq_or htk htj with h | h
    · refine ⟨t2, fun h2 => ht12 (h.symm.trans h2.symm), htt2, fun z hz1 hz2 => htk z ?_ hz2⟩
      rw [← h]; exact hz1
    · refine ⟨t1, fun h1 => ht12 (h1.trans h), htt1, fun z hz1 hz2 => htk z hz2 ?_⟩
      rw [← h]; exact hz1
  have hki : k ≠ i := fun h => htk' (h ▸ hti)
  -- u: coordinate j is free
  obtain ⟨u, hu, hDu, huj⟩ := hA j
  obtain ⟨y, hsy, huy⟩ := share_fixed' hq hP hs hu ⟨i, j, hij, hsi, hsj, hsk⟩
  have hui : u i ≠ none := by
    rcases fixed_eq_or hsk hsy with rfl | rfl
    · exact huy
    · exact absurd huj huy
  obtain ⟨z, htz, huz⟩ := share_fixed' hq hP ht hu ⟨j, k, fun h => hkj h.symm, htj, htk', htkz⟩
  have huk : u k ≠ none := by
    rcases fixed_eq_or htkz htz with rfl | rfl
    · exact absurd huj huz
    · exact huz
  obtain ⟨u1, u2, hu12, huu1, huu2, hukz⟩ := hDu
  have hukz' : ∀ z, z ≠ i → z ≠ k → u z = none := by
    intro z hzi hzk
    by_contra hz
    rcases three_in_two (fixed_eq_or hukz hui) (fixed_eq_or hukz huk) (fixed_eq_or hukz hz)
      (fun h => hki h.symm) with h | h
    · exact hzi h
    · exact hzk h
  -- the fourth coordinate m
  obtain ⟨m, hmi, hmj, hmk⟩ := fourth i j k
  obtain ⟨w, hw, hDw, hwm⟩ := hB m
  obtain ⟨w1, w2, hw12, hww1, hww2, hwkz⟩ := hDw
  obtain ⟨a, hsa, hwa⟩ := share_fixed' hq hP hs hw ⟨i, j, hij, hsi, hsj, hsk⟩
  obtain ⟨b, htb, hwb⟩ := share_fixed' hq hP ht hw ⟨j, k, fun h => hkj h.symm, htj, htk', htkz⟩
  obtain ⟨c, huc, hwc⟩ := share_fixed' hq hP hu hw ⟨i, k, fun h => hki h.symm, hui, huk, hukz'⟩
  have ha := fixed_eq_or hsk hsa
  have hb := fixed_eq_or htkz htb
  have hc := fixed_eq_or hukz' huc
  have hma : m ≠ a := by rcases ha with rfl | rfl <;> assumption
  have hba : b = a := by
    rcases three_in_two (fixed_eq_or hwkz hwm) (fixed_eq_or hwkz hwa) (fixed_eq_or hwkz hwb) hma
      with h | h
    · rcases hb with rfl | rfl
      · exact absurd h.symm hmj
      · exact absurd h.symm hmk
    · exact h
  have hca : c = a := by
    rcases three_in_two (fixed_eq_or hwkz hwm) (fixed_eq_or hwkz hwa) (fixed_eq_or hwkz hwc) hma
      with h | h
    · rcases hc with rfl | rfl
      · exact absurd h.symm hmi
      · exact absurd h.symm hmk
    · exact h
  subst hba
  subst hca
  rcases ha with rfl | rfl
  · rcases hb with h | h
    · exact hij h
    · exact hki h.symm
  · rcases hc with h | h
    · exact hij h.symm
    · exact hkj h.symm

end SubcubeFour.Structure

#print axioms SubcubeFour.Structure.conflict
#print axioms SubcubeFour.Structure.share_fixed
#print axioms SubcubeFour.Structure.share_other_fixed
#print axioms SubcubeFour.Structure.slice_planes_le
#print axioms SubcubeFour.Structure.star_or_triangle
#print axioms SubcubeFour.Structure.fiber_reducible
#print axioms SubcubeFour.Structure.pts_injective
#print axioms SubcubeFour.Structure.closed_subcube

/-! ## The lower bound 2q² − 2q + 1

Star case (all 2-dimensional parts fix coordinate c): the slice x_c = a contains at most q − 1
2-dimensional parts (`slice_planes_le`), so a_2 ≤ q(q − 1).
Triangle case (coordinate k is free in all 2-dimensional parts, and not a star): the set P of parts
with fixed pairs {i,j}, {i,l}, {j,l} is bounded by products of value projections
(|P_ij| ≤ α_i α_j, etc.). Two projections of the same coordinate are disjoint
(`share_other_fixed`), so α + β ≤ q. An inequality on numbers gives a_2 ≤ q² − q + 1.
From the volume identity a_0 + q a_1 + q² a_2 = q⁴ and |F| = a_0 + a_1 + a_2 we get
|F| ≥ q³ − (q − 1) a_2 ≥ 2q² − 2q + 1.
-/

namespace SubcubeFour.Bound

open Subcube SubcubeFour.Volume SubcubeFour.Structure

variable {q : ℕ}

/-- For n = 4, a subcube with exactly two free coordinates fixes exactly two coordinates. -/
theorem twofix_of_nstar {s : Cube q 4} (h : nstar s = 2) : TwoFix s := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 4))) (fun i => s i = none)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 : (Finset.univ.filter (fun i => ¬ s i = none)).card = 2 := by
    unfold nstar at h
    omega
  obtain ⟨x, y, hxy, hxyeq⟩ := Finset.card_eq_two.mp h2
  have hx : s x ≠ none := by
    have : x ∈ Finset.univ.filter (fun i => ¬ s i = none) := by rw [hxyeq]; simp
    exact (Finset.mem_filter.mp this).2
  have hy : s y ≠ none := by
    have : y ∈ Finset.univ.filter (fun i => ¬ s i = none) := by rw [hxyeq]; simp
    exact (Finset.mem_filter.mp this).2
  refine ⟨x, y, hxy, hx, hy, fun k hkx hky => ?_⟩
  by_contra hk
  have : k ∈ Finset.univ.filter (fun i => ¬ s i = none) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  rw [hxyeq] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h' | h'
  · exact hkx h'
  · exact hky h'

/-- If s is a 2-dimensional part in the slice x_c = a (with other fixed coordinate j) and t is a
2-dimensional part in the same slice, then t fixes the same j and its other coordinates are free. -/
theorem star_slice_sub (hq : 0 < q) {F : Finset (Cube q 4)} (hP : IsPartition F) {c j : Fin 4}
    {s t : Cube q 4} (hs : s ∈ F) (ht : t ∈ F) (hjc : j ≠ c) {a : Fin q}
    (hsc : s c = some a) (hsj : s j ≠ none) (hsr : ∀ k, k ≠ c → k ≠ j → s k = none)
    (htc : t c = some a) (hDt : TwoFix t) :
    t j ≠ none ∧ ∀ k, k ≠ c → k ≠ j → t k = none := by
  have htj : t j ≠ none := by
    by_cases hst : s = t
    · subst hst; exact hsj
    · obtain ⟨m, hmc, hsm, htm⟩ := share_other_fixed hq hP hs ht hst hsc htc
      have hmj : m = j := by
        by_contra hmj
        exact hsm (hsr m hmc hmj)
      rw [← hmj]; exact htm
  refine ⟨htj, fun k hkc hkj => ?_⟩
  obtain ⟨x, y, hxy, hx, hy, hr⟩ := hDt
  by_contra hk
  have htc' : t c ≠ none := by rw [htc]; simp
  rcases three_in_two (fixed_eq_or hr htc') (fixed_eq_or hr htj) (fixed_eq_or hr hk)
    (Ne.symm hjc) with h | h
  · exact hkc h
  · exact hkj h

open Classical in
/-- Star case: the bound for each slice. -/
theorem star_slice_le (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F)
    (hR : ¬ Reducible F) (c : Fin 4) (a : Fin q) :
    (F.filter (fun s => TwoFix s ∧ s c = some a)).card ≤ q - 1 := by
  by_cases hne : (F.filter (fun s => TwoFix s ∧ s c = some a)).Nonempty
  · obtain ⟨s, hs⟩ := hne
    obtain ⟨hsF, hDs, hsc⟩ := Finset.mem_filter.mp hs
    have hsc' : s c ≠ none := by rw [hsc]; simp
    obtain ⟨j, hjc, hsj, hsr⟩ :
        ∃ j, j ≠ c ∧ s j ≠ none ∧ ∀ k, k ≠ c → k ≠ j → s k = none := by
      obtain ⟨x, y, hxy, hx, hy, hr⟩ := hDs
      rcases fixed_eq_or hr hsc' with h | h
      · refine ⟨y, fun h' => hxy (h'.trans h).symm, hy, fun k hkc hky => hr k ?_ hky⟩
        rw [← h]; exact hkc
      · refine ⟨x, fun h' => hxy (h'.trans h), hx, fun k hkc hkx => hr k hkx ?_⟩
        rw [← h]; exact hkc
    refine le_trans (Finset.card_le_card ?_) (slice_planes_le hq hP hR c j a)
    intro t ht
    obtain ⟨htF, hDt, htc⟩ := Finset.mem_filter.mp ht
    have h2 := star_slice_sub (by omega) hP hsF htF hjc hsc hsj hsr htc hDt
    exact Finset.mem_filter.mpr ⟨htF, htc, h2.1, h2.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Star case: a_2 ≤ q(q − 1). -/
theorem star_cnt_le (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F)
    (hR : ¬ Reducible F) (c : Fin 4) (hc : ∀ s ∈ F, TwoFix s → s c ≠ none) :
    cnt F 2 ≤ q * (q - 1) := by
  classical
  have hsub : F.filter (fun s => nstar s = 2) ⊆
      (Finset.univ : Finset (Fin q)).biUnion
        (fun a => F.filter (fun s => TwoFix s ∧ s c = some a)) := by
    intro s hs
    obtain ⟨hsF, hs2⟩ := Finset.mem_filter.mp hs
    have hD := twofix_of_nstar hs2
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hc s hsF hD)
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsF, hD, ha⟩⟩
  calc cnt F 2 = (F.filter (fun s => nstar s = 2)).card := rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ a : Fin q, (F.filter (fun s => TwoFix s ∧ s c = some a)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin q, (q - 1) := Finset.sum_le_sum fun a _ => by
        convert star_slice_le hq hP hR c a
    _ = q * (q - 1) := by simp

/-- Parts fixing exactly the coordinates u, v. -/
abbrev P (F : Finset (Cube q 4)) (u v : Fin 4) : Finset (Cube q 4) :=
  F.filter (fun s => s u ≠ none ∧ s v ≠ none ∧ ∀ w, w ≠ u → w ≠ v → s w = none)

theorem card_P_le (F : Finset (Cube q 4)) (u v : Fin 4) :
    (P F u v).card ≤
      ((P F u v).image (fun s => s u)).card * ((P F u v).image (fun s => s v)).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun s => (s u, s v)) ?_ ?_
  · intro s hs
    have hs' : s ∈ P F u v := hs
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs', Finset.mem_image_of_mem _ hs'⟩
  · intro s hs t ht hst
    have hs' : s ∈ P F u v := hs
    have ht' : t ∈ P F u v := ht
    simp only [Prod.mk.injEq] at hst
    have hs'' := (Finset.mem_filter.mp hs').2
    have ht'' := (Finset.mem_filter.mp ht').2
    funext w
    by_cases hwu : w = u
    · rw [hwu]; exact hst.1
    · by_cases hwv : w = v
      · rw [hwv]; exact hst.2
      · rw [hs''.2.2 w hwu hwv, ht''.2.2 w hwu hwv]

/-- A part with fixed pair {u,v} and a part with fixed pair {u,w} (v ≠ w) do not fix coordinate u
to the same value. -/
theorem proj_disj (hq : 0 < q) {F : Finset (Cube q 4)} (hP : IsPartition F) {u v w : Fin 4}
    (hvu : v ≠ u) (hvw : v ≠ w) {s t : Cube q 4} (hs : s ∈ F) (ht : t ∈ F)
    (hsu : s u ≠ none) (hsv : s v ≠ none) (hsr : ∀ m, m ≠ u → m ≠ v → s m = none)
    (htw : t w ≠ none) (htr : ∀ m, m ≠ u → m ≠ w → t m = none)
    (heq : s u = t u) : False := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hsu
  have hst : s ≠ t := by
    intro h
    subst h
    exact hsv (htr v hvu hvw)
  obtain ⟨m, hmu, hsm, htm⟩ := share_other_fixed hq hP hs ht hst ha (heq.symm.trans ha)
  have h1 : m = v := by
    by_contra h; exact hsm (hsr m hmu h)
  have h2 : m = w := by
    by_contra h; exact htm (htr m hmu h)
  exact hvw (h1.symm.trans h2)

theorem proj_card_le (hq : 0 < q) {F : Finset (Cube q 4)} (hP : IsPartition F) {u v w : Fin 4}
    (hvu : v ≠ u) (hvw : v ≠ w)
    (X Y : Finset (Cube q 4)) (hX : X ⊆ F) (hY : Y ⊆ F)
    (hXp : ∀ s ∈ X, s u ≠ none ∧ s v ≠ none ∧ ∀ m, m ≠ u → m ≠ v → s m = none)
    (hYp : ∀ t ∈ Y, t u ≠ none ∧ t w ≠ none ∧ ∀ m, m ≠ u → m ≠ w → t m = none) :
    (X.image (fun s => s u)).card + (Y.image (fun s => s u)).card ≤ q := by
  classical
  have hdisj : Disjoint (X.image (fun s => s u)) (Y.image (fun s => s u)) := by
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    obtain ⟨s, hs, hso⟩ := Finset.mem_image.mp ho1
    obtain ⟨t, ht, hto⟩ := Finset.mem_image.mp ho2
    obtain ⟨hsu, hsv, hsr⟩ := hXp s hs
    obtain ⟨-, htw, htr⟩ := hYp t ht
    exact proj_disj hq hP hvu hvw (hX hs) (hY ht) hsu hsv hsr htw htr (hso.trans hto.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : X.image (fun s => s u) ∪ Y.image (fun s => s u) ⊆
      (Finset.univ : Finset (Option (Fin q))).erase none := by
    intro o ho
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp ho with h | h
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact (hXp s hs).1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact (hYp t ht).1
  calc _ ≤ ((Finset.univ : Finset (Option (Fin q))).erase none).card := Finset.card_le_card hsub
    _ = q := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option,
        Fintype.card_fin]
      omega

theorem others (k : Fin 4) : ∃ i j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ i ≠ k ∧ j ≠ k ∧ l ≠ k ∧
    ∀ m, m = i ∨ m = j ∨ m = l ∨ m = k := by
  revert k; decide

theorem mem_P_of {s : Cube q 4} {x y u v : Fin 4} (hxy : x ≠ y)
    (hr : ∀ m, m ≠ x → m ≠ y → s m = none) (hx : s x ≠ none) (hy : s y ≠ none)
    (hu : x = u ∨ x = v) (hv : y = u ∨ y = v) :
    s u ≠ none ∧ s v ≠ none ∧ ∀ w, w ≠ u → w ≠ v → s w = none := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨hx, hy, hr⟩
  · exact ⟨hy, hx, fun w h1 h2 => hr w h2 h1⟩
  · exact absurd rfl hxy

theorem mem_P_of_two {F : Finset (Cube q 4)} {s : Cube q 4} (hsF : s ∈ F) (hD : TwoFix s)
    {u v a b : Fin 4} (hall : ∀ m, m = u ∨ m = v ∨ m = a ∨ m = b)
    (ha : s a = none) (hb : s b = none) : s ∈ P F u v := by
  obtain ⟨x, y, hxy, hx, hy, hr⟩ := hD
  have two : ∀ z, s z ≠ none → z = u ∨ z = v := by
    intro z hz
    rcases hall z with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by rw [h]; exact ha) hz
    · exact absurd (by rw [h]; exact hb) hz
  exact Finset.mem_filter.mpr ⟨hsF, mem_P_of hxy hr hx hy (two x hx) (two y hy)⟩

theorem tri_num (q x1 y1 x2 y2 x3 y3 : ℤ) (hx1 : 1 ≤ x1) (hy1 : 1 ≤ y1) (hx2 : 1 ≤ x2)
    (hy2 : 1 ≤ y2) (hx3 : 1 ≤ x3) (hy3 : 1 ≤ y3) (h1 : x1 + y1 ≤ q) (h2 : x2 + y2 ≤ q)
    (h3 : x3 + y3 ≤ q) : x1 * x2 + y1 * x3 + y2 * y3 ≤ q ^ 2 - q + 1 := by
  have e1 : y1 * x3 ≤ (q - x1) * x3 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ q - x1 - y1 by linarith) (show (0:ℤ) ≤ x3 by linarith)]
  have e2 : y2 * y3 ≤ (q - x2) * (q - x3) := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ q - x2 - y2 by linarith) (show (0:ℤ) ≤ q - x3 by linarith),
      mul_nonneg (show (0:ℤ) ≤ y2 by linarith) (show (0:ℤ) ≤ q - x3 - y3 by linarith)]
  rcases le_or_gt q (x1 + x3) with h | h
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ q - 1 - x2 by linarith) (show (0:ℤ) ≤ x1 + x3 - q by linarith),
      mul_nonneg (show (0:ℤ) ≤ q - 1 - x1 by linarith) (show (0:ℤ) ≤ q - 1 - x3 by linarith)]
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ x2 - 1 by linarith) (show (0:ℤ) ≤ q - x1 - x3 by linarith),
      mul_nonneg (show (0:ℤ) ≤ x1 - 1 by linarith) (show (0:ℤ) ≤ x3 - 1 by linarith)]

theorem tri_num_nat (q x1 y1 x2 y2 x3 y3 : ℕ) (hx1 : 1 ≤ x1) (hy1 : 1 ≤ y1) (hx2 : 1 ≤ x2)
    (hy2 : 1 ≤ y2) (hx3 : 1 ≤ x3) (hy3 : 1 ≤ y3) (h1 : x1 + y1 ≤ q) (h2 : x2 + y2 ≤ q)
    (h3 : x3 + y3 ≤ q) : x1 * x2 + y1 * x3 + y2 * y3 + q ≤ q ^ 2 + 1 := by
  have := tri_num (q : ℤ) x1 y1 x2 y2 x3 y3 (by exact_mod_cast hx1) (by exact_mod_cast hy1)
    (by exact_mod_cast hx2) (by exact_mod_cast hy2) (by exact_mod_cast hx3)
    (by exact_mod_cast hy3) (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
  have h' : ((x1 * x2 + y1 * x3 + y2 * y3 + q : ℕ) : ℤ) ≤ ((q ^ 2 + 1 : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

/-- Triangle case (coordinate k free in all 2-dimensional parts, not a star):
a_2 + q ≤ q² + 1. -/
theorem tri_cnt_le (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F) (k : Fin 4)
    (hk : ∀ s ∈ F, TwoFix s → s k = none) (hns : ∀ c, ∃ s ∈ F, TwoFix s ∧ s c = none) :
    cnt F 2 + q ≤ q ^ 2 + 1 := by
  classical
  have hq0 : 0 < q := by omega
  obtain ⟨i, j, l, hij, hil, hjl, hik, hjk, hlk, hall⟩ := others k
  have hsub : F.filter (fun s => nstar s = 2) ⊆ P F i j ∪ P F i l ∪ P F j l := by
    intro s hs
    obtain ⟨hsF, hs2⟩ := Finset.mem_filter.mp hs
    have hD := twofix_of_nstar hs2
    have hsk := hk s hsF hD
    obtain ⟨x, y, hxy, hx, hy, hr⟩ := hD
    have three : ∀ z, s z ≠ none → z = i ∨ z = j ∨ z = l := by
      intro z hz
      rcases hall z with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd (by rw [h]; exact hsk) hz
    have key : ∀ u v, (x = u ∨ x = v) → (y = u ∨ y = v) → s ∈ P F u v :=
      fun u v hu hv => Finset.mem_filter.mpr ⟨hsF, mem_P_of hxy hr hx hy hu hv⟩
    rcases three x hx with hx1 | hx1 | hx1 <;> rcases three y hy with hy1 | hy1 | hy1
    · exact absurd (hx1.trans hy1.symm) hxy
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (key i j (Or.inl hx1) (Or.inr hy1)))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (key i l (Or.inl hx1) (Or.inr hy1)))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (key i j (Or.inr hx1) (Or.inl hy1)))))
    · exact absurd (hx1.trans hy1.symm) hxy
    · exact Finset.mem_union.mpr (Or.inr (key j l (Or.inl hx1) (Or.inr hy1)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (key i l (Or.inr hx1) (Or.inl hy1)))))
    · exact Finset.mem_union.mpr (Or.inr (key j l (Or.inr hx1) (Or.inl hy1)))
    · exact absurd (hx1.trans hy1.symm) hxy
  -- the three sets P are nonempty (not a star)
  have hne_jl : (P F j l).Nonempty := by
    obtain ⟨s, hsF, hD, hsi⟩ := hns i
    have hall' : ∀ m, m = j ∨ m = l ∨ m = i ∨ m = k := fun m => by
      rcases hall m with h | h | h | h <;> tauto
    exact ⟨s, mem_P_of_two hsF hD hall' hsi (hk s hsF hD)⟩
  have hne_il : (P F i l).Nonempty := by
    obtain ⟨s, hsF, hD, hsj⟩ := hns j
    have hall' : ∀ m, m = i ∨ m = l ∨ m = j ∨ m = k := fun m => by
      rcases hall m with h | h | h | h <;> tauto
    exact ⟨s, mem_P_of_two hsF hD hall' hsj (hk s hsF hD)⟩
  have hne_ij : (P F i j).Nonempty := by
    obtain ⟨s, hsF, hD, hsl⟩ := hns l
    exact ⟨s, mem_P_of_two hsF hD hall hsl (hk s hsF hD)⟩
  -- sizes of the projections
  have mP : ∀ {u v : Fin 4} {s : Cube q 4}, s ∈ P F u v →
      s u ≠ none ∧ s v ≠ none ∧ ∀ m, m ≠ u → m ≠ v → s m = none :=
    fun hs => (Finset.mem_filter.mp hs).2
  have mP' : ∀ {u v : Fin 4} {s : Cube q 4}, s ∈ P F u v →
      s v ≠ none ∧ s u ≠ none ∧ ∀ m, m ≠ v → m ≠ u → s m = none :=
    fun hs => ⟨(mP hs).2.1, (mP hs).1, fun m h1 h2 => (mP hs).2.2 m h2 h1⟩
  have hPF : ∀ u v, P F u v ⊆ F := fun u v => Finset.filter_subset _ _
  have c1 := proj_card_le hq0 hP (u := i) (v := j) (w := l) (Ne.symm hij) hjl
    (P F i j) (P F i l) (hPF i j) (hPF i l) (fun s hs => mP hs) (fun t ht => mP ht)
  have c2 := proj_card_le hq0 hP (u := j) (v := i) (w := l) hij hil
    (P F i j) (P F j l) (hPF i j) (hPF j l) (fun s hs => mP' hs) (fun t ht => mP ht)
  have c3 := proj_card_le hq0 hP (u := l) (v := i) (w := j) hil hij
    (P F i l) (P F j l) (hPF i l) (hPF j l) (fun s hs => mP' hs) (fun t ht => mP' ht)
  have b1 := card_P_le F i j
  have b2 := card_P_le F i l
  have b3 := card_P_le F j l
  have pos : ∀ (X : Finset (Cube q 4)) (f : Cube q 4 → Option (Fin q)), X.Nonempty →
      1 ≤ (X.image f).card := fun X f hX => Finset.card_pos.mpr (hX.image f)
  have hnum := tri_num_nat q
    ((P F i j).image (fun s => s i)).card ((P F i l).image (fun s => s i)).card
    ((P F i j).image (fun s => s j)).card ((P F j l).image (fun s => s j)).card
    ((P F i l).image (fun s => s l)).card ((P F j l).image (fun s => s l)).card
    (pos _ _ hne_ij) (pos _ _ hne_il) (pos _ _ hne_ij) (pos _ _ hne_jl) (pos _ _ hne_il)
    (pos _ _ hne_jl) c1 c2 c3
  have hcnt : cnt F 2 ≤ (P F i j).card + (P F i l).card + (P F j l).card := by
    calc cnt F 2 = (F.filter (fun s => nstar s = 2)).card := rfl
      _ ≤ (P F i j ∪ P F i l ∪ P F j l).card := Finset.card_le_card hsub
      _ ≤ (P F i j ∪ P F i l).card + (P F j l).card := Finset.card_union_le _ _
      _ ≤ (P F i j).card + (P F i l).card + (P F j l).card := by
          have := Finset.card_union_le (P F i j) (P F i l)
          omega
  calc cnt F 2 + q ≤ (P F i j).card + (P F i l).card + (P F j l).card + q := by omega
    _ ≤ ((P F i j).image (fun s => s i)).card * ((P F i j).image (fun s => s j)).card
        + ((P F i l).image (fun s => s i)).card * ((P F i l).image (fun s => s l)).card
        + ((P F j l).image (fun s => s j)).card * ((P F j l).image (fun s => s l)).card + q := by
          omega
    _ ≤ q ^ 2 + 1 := hnum

/-- All cases: a_2 + q ≤ q² + 1. -/
theorem a2_le (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F) (hR : ¬ Reducible F) :
    cnt F 2 + q ≤ q ^ 2 + 1 := by
  have hsq : q * (q - 1) + q = q ^ 2 := by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  by_cases hst : ∃ c, ∀ s ∈ F, TwoFix s → s c ≠ none
  · obtain ⟨c, hc⟩ := hst
    have h1 := star_cnt_le hq hP hR c hc
    calc cnt F 2 + q ≤ q * (q - 1) + q := Nat.add_le_add_right h1 q
      _ = q ^ 2 := hsq
      _ ≤ q ^ 2 + 1 := Nat.le_succ _
  · push Not at hst
    rcases star_or_triangle (by omega) hP with ⟨c, hc⟩ | ⟨k, hk⟩
    · obtain ⟨s, hsF, hD, hsc⟩ := hst c
      exact absurd hsc (hc s hsF hD)
    · exact tri_cnt_le hq hP k hk hst

end SubcubeFour.Bound

open SubcubeFour.Bound in
/-- **A weaker lower bound**: for q ≥ 2 and a tight irreducible subcube partition F of
{0,…,q−1}^4, `2q² − 2q + 1 ≤ |F|` (the conjectured value is 3q(q−1)+1). -/
theorem card_lower (q : ℕ) (hq : 2 ≤ q) (F : Finset (Cube q 4)) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) : 2 * q ^ 2 - 2 * q + 1 ≤ F.card := by
  have hF : ∀ s ∈ F, nstar s ≤ 2 := fun s hs => nstar_le_two hq hP hR hT hs
  have hV := SubcubeFour.Volume.vol_eq hP hF
  have hC := SubcubeFour.Volume.card_eq hF
  have hA := a2_le hq hP hR
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hV' : (cnt F 0 : ℤ) + (p + 1) * cnt F 1 + (p + 1) ^ 2 * cnt F 2 = (p + 1) ^ 4 := by
    exact_mod_cast hV
  have hC' : (F.card : ℤ) = cnt F 0 + cnt F 1 + cnt F 2 := by exact_mod_cast hC
  have hA' : (cnt F 2 : ℤ) + (p + 1) ≤ (p + 1) ^ 2 + 1 := by exact_mod_cast hA
  have h0 : (0 : ℤ) ≤ cnt F 0 := by positivity
  have key : ((p : ℤ) + 1) * (2 * (p + 1) ^ 2 - 2 * (p + 1) + 1) ≤ ((p : ℤ) + 1) * F.card := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ p * (p + 1) by positivity)
        (show (0 : ℤ) ≤ (p + 1) ^ 2 + 1 - (p + 1) - cnt F 2 by linarith),
      mul_nonneg (show (0 : ℤ) ≤ p by linarith) h0]
  have hz : (2 * (p + 1) ^ 2 - 2 * (p + 1) + 1 : ℤ) ≤ F.card :=
    le_of_mul_le_mul_left key (by positivity)
  have h2q : 2 * (p + 1) ≤ 2 * (p + 1) ^ 2 := by nlinarith
  zify [h2q]
  linarith

#print axioms SubcubeFour.Bound.star_cnt_le
#print axioms SubcubeFour.Bound.tri_cnt_le
#print axioms SubcubeFour.Bound.a2_le
#print axioms card_lower

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure SubcubeFour.Bound

/-! # The conjectured bound -/

namespace SubcubeFour.Main

section General
variable {q n : ℕ}

/-- If two distinct parts of a partition are such that at every coordinate one of them is free or
their values agree, we have a contradiction (they have a common point). -/
theorem clash (hq : 0 < q) {F : Finset (Cube q n)} (hP : IsPartition F) {s t : Cube q n}
    (hs : s ∈ F) (ht : t ∈ F) (hne : s ≠ t)
    (h : ∀ m, s m = none ∨ t m = none ∨ s m = t m) : False := by
  obtain ⟨i, b, c, hb, hc, hbc⟩ := conflict hq hP hs ht hne
  rcases h i with h | h | h
  · rw [hb] at h; exact Option.some_ne_none _ h
  · rw [hc] at h; exact Option.some_ne_none _ h
  · rw [hb, hc] at h; exact hbc (Option.some.inj h)

/-- The subcube fixing coordinate i to a and coordinate j to b, with all other coordinates free. -/
def pl (i j : Fin n) (a b : Fin q) : Cube q n :=
  fun m => if m = i then some a else if m = j then some b else none

/-- Rectangle lemma: if `pl i j a b'` and `pl i j a' b` are parts of F, then so is
`pl i j a b`. -/
theorem rect (hq : 2 ≤ q) {F : Finset (Cube q n)} (hP : IsPartition F) (hR : ¬ Reducible F)
    {i j : Fin n} (hij : i ≠ j) {a a' b b' : Fin q}
    (h1 : pl i j a b' ∈ F) (h2 : pl i j a' b ∈ F) : pl i j a b ∈ F := by
  by_cases hb : b' = b
  · subst hb; exact h1
  have hpi : ∀ a b : Fin q, pl i j a b i = some a := fun a b => by simp [pl]
  have hpj : ∀ a b : Fin q, pl i j a b j = some b := fun a b => by simp [pl, hij.symm]
  have hpo : ∀ a b : Fin q, ∀ m, m ≠ i → m ≠ j → pl i j a b m = none :=
    fun a b m h1 h2 => by simp [pl, h1, h2]
  have hmem : ∀ a b (y : Fin n → Fin q), y ∈ (pl i j a b).pts ↔ y i = a ∧ y j = b := by
    intro a b y
    constructor
    · intro hy
      exact ⟨val_of_some (hpi a b) hy, val_of_some (hpj a b) hy⟩
    · rintro ⟨e1, e2⟩
      rw [mem_pts]; intro m
      by_cases hm : m = i
      · subst hm; right; rw [hpi, e1]
      by_cases hmj : m = j
      · subst hmj; right; rw [hpj, e2]
      left; exact hpo a b m hm hmj
  apply closed_subcube hq hP hR
  · rintro s hs ⟨x, hxs, hxc⟩
    obtain ⟨hxi, hxj⟩ := (hmem a b x).1 hxc
    have hsi : s i = some a := by
      rcases (mem_pts.mp hxs) i with h | h
      · exfalso
        have hy : Function.update x i a' ∈ s.pts := update_mem_of_none h hxs a'
        have hy2 : Function.update x i a' ∈ (pl i j a' b).pts := by
          rw [hmem]; simp [Function.update_of_ne hij.symm, hxj]
        have := eq_of_mem_mem hP hs h2 hy hy2
        rw [this, hpi] at h; exact Option.some_ne_none _ h
      · rw [h, hxi]
    have hsj : s j = some b := by
      rcases (mem_pts.mp hxs) j with h | h
      · exfalso
        have hy : Function.update x j b' ∈ s.pts := update_mem_of_none h hxs b'
        have hy2 : Function.update x j b' ∈ (pl i j a b').pts := by
          rw [hmem]; simp [Function.update_of_ne hij, hxi]
        have := eq_of_mem_mem hP hs h1 hy hy2
        rw [this, hpj] at h; exact Option.some_ne_none _ h
      · rw [h, hxj]
    intro y hy
    rw [hmem]
    exact ⟨val_of_some hsi hy, val_of_some hsj hy⟩
  · refine ⟨pl i j a b', h1, fun hsub => hb ?_⟩
    have hx := pt_mem (pl i j a b') a
    have e1 := ((hmem a b' _).1 hx).2
    have e2 := ((hmem a b _).1 (hsub hx)).2
    exact e1.symm.trans e2

end General

/-! ## Permutations of coordinates -/

section Perm
variable {q : ℕ}

def pf (σ : Equiv.Perm (Fin 4)) (F : Finset (Cube q 4)) : Finset (Cube q 4) :=
  F.image (fun s => s ∘ σ)

theorem comp_inj (σ : Equiv.Perm (Fin 4)) : Function.Injective (fun s : Cube q 4 => s ∘ σ) := by
  intro s t h
  funext i
  have := congrFun h (σ.symm i)
  simpa using this

theorem mem_pf {σ : Equiv.Perm (Fin 4)} {F : Finset (Cube q 4)} {s : Cube q 4} :
    s ∈ pf σ F ↔ s ∘ σ.symm ∈ F := by
  unfold pf
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    convert ht using 1
    funext i; simp
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, by funext i; simp⟩

theorem comp_mem_pf {σ : Equiv.Perm (Fin 4)} {F : Finset (Cube q 4)} {s : Cube q 4}
    (hs : s ∈ F) : s ∘ σ ∈ pf σ F := Finset.mem_image_of_mem _ hs

theorem card_pf (σ : Equiv.Perm (Fin 4)) (F : Finset (Cube q 4)) : (pf σ F).card = F.card :=
  Finset.card_image_of_injective _ (comp_inj σ)

theorem pts_comp (s : Cube q 4) (σ : Equiv.Perm (Fin 4)) (y : Fin 4 → Fin q) :
    y ∘ σ ∈ Cube.pts (s ∘ σ) ↔ y ∈ s.pts := by
  simp only [mem_pts]
  constructor
  · intro h j
    have := h (σ.symm j)
    simpa using this
  · intro h i
    exact h (σ i)

theorem eta_comp (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Fin q) : x = (x ∘ σ.symm) ∘ σ := by
  funext i; simp

theorem part_pf (σ : Equiv.Perm (Fin 4)) {F : Finset (Cube q 4)} (hP : IsPartition F) :
    IsPartition (pf σ F) := by
  constructor
  · intro s hs t ht hst
    obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp ht
    rw [Set.disjoint_left]
    intro x hxs hxt
    rw [eta_comp σ x, pts_comp] at hxs hxt
    exact hst (by rw [eq_of_mem_mem hP hs0 ht0 hxs hxt])
  · intro x
    obtain ⟨s, hs, hxs⟩ := hP.2 (x ∘ σ.symm)
    refine ⟨s ∘ σ, comp_mem_pf hs, ?_⟩
    rw [eta_comp σ x, pts_comp]
    exact hxs

theorem red_pf (σ : Equiv.Perm (Fin 4)) {F : Finset (Cube q 4)} (h : Reducible F) :
    Reducible (pf σ F) := by
  obtain ⟨G, hG, h1, h2, c, hc⟩ := h
  refine ⟨pf σ G, Finset.image_subset_image hG, by rw [card_pf]; exact h1,
    by rw [card_pf, card_pf]; exact h2, c ∘ σ, ?_⟩
  ext x
  rw [eta_comp σ x, pts_comp, hc]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hxs⟩
    exact ⟨s ∘ σ, comp_mem_pf hs, (pts_comp s σ _).2 hxs⟩
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨s0, hs0, (pts_comp s0 σ _).1 hxs⟩

theorem pf_pf (σ : Equiv.Perm (Fin 4)) (F : Finset (Cube q 4)) : pf σ.symm (pf σ F) = F := by
  unfold pf
  rw [Finset.image_image]
  convert Finset.image_id (s := F) using 2
  funext s
  funext i
  simp

theorem irr_pf (σ : Equiv.Perm (Fin 4)) {F : Finset (Cube q 4)} (hR : ¬ Reducible F) :
    ¬ Reducible (pf σ F) := by
  intro h
  apply hR
  have := red_pf σ.symm h
  rwa [pf_pf] at this

theorem tight_pf (σ : Equiv.Perm (Fin 4)) {F : Finset (Cube q 4)} (hT : Tight F) :
    Tight (pf σ F) := by
  intro i
  obtain ⟨s, hs, hsi⟩ := hT (σ i)
  exact ⟨s ∘ σ, comp_mem_pf hs, by simpa using hsi⟩

theorem nstar_comp (s : Cube q 4) (σ : Equiv.Perm (Fin 4)) : nstar (s ∘ σ) = nstar s := by
  unfold nstar
  apply Finset.card_bij' (fun i _ => σ i) (fun j _ => σ.symm j) <;> simp

theorem cnt_pf (σ : Equiv.Perm (Fin 4)) (F : Finset (Cube q 4)) (d : ℕ) :
    cnt (pf σ F) d = cnt F d := by
  classical
  unfold cnt pf
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (comp_inj σ)]
  congr 1
  apply Finset.filter_congr
  intro s _
  simp [nstar_comp]

theorem twofix_comp (σ : Equiv.Perm (Fin 4)) {s : Cube q 4} (h : TwoFix s) : TwoFix (s ∘ σ) := by
  obtain ⟨i, j, hij, hi, hj, hr⟩ := h
  refine ⟨σ.symm i, σ.symm j, fun e => hij (by simpa using e), by simpa using hi,
    by simpa using hj, fun k hk1 hk2 => ?_⟩
  show s (σ k) = none
  apply hr
  · intro e; apply hk1; rw [← e]; simp
  · intro e; apply hk2; rw [← e]; simp

end Perm

end SubcubeFour.Main

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure SubcubeFour.Bound

namespace SubcubeFour.Main

variable {q : ℕ}

/-! ## Frame of the triangle case (coordinate 3 free in all 2-dimensional parts) -/

theorem nstar_eq (s : Cube q 4) : nstar s = (if s 0 = none then 1 else 0) +
    (if s 1 = none then 1 else 0) + (if s 2 = none then 1 else 0) +
    (if s 3 = none then 1 else 0) := by
  unfold nstar; rw [Finset.card_filter, Fin.sum_univ_four]

theorem nstar_of_twofix {s : Cube q 4} (h : TwoFix s) : nstar s = 2 := by
  classical
  obtain ⟨i, j, hij, hi, hj, hr⟩ := h
  unfold nstar
  have : Finset.univ.filter (fun k => s k = none) = ({i, j} : Finset (Fin 4))ᶜ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro hk; exact ⟨fun e => hi (e ▸ hk), fun e => hj (e ▸ hk)⟩
    · rintro ⟨h1, h2⟩; exact hr k h1 h2
  rw [this, Finset.card_compl, Finset.card_pair hij]
  rfl

structure Tri (F : Finset (Cube q 4)) : Prop where
  q2 : 2 ≤ q
  part : IsPartition F
  irr : ¬ Reducible F
  tight : Tight F
  tri : ∀ s ∈ F, TwoFix s → s 3 = none
  ns : ∀ c, ∃ s ∈ F, TwoFix s ∧ s c = none

def p01 (a b : Fin q) : Cube q 4 := ![some a, some b, none, none]
def p02 (a c : Fin q) : Cube q 4 := ![some a, none, some c, none]
def p12 (b c : Fin q) : Cube q 4 := ![none, some b, some c, none]

theorem pl01 (a b : Fin q) : (pl 0 1 a b : Cube q 4) = p01 a b := by
  funext m; fin_cases m <;> simp [pl, p01]
theorem pl02 (a b : Fin q) : (pl 0 2 a b : Cube q 4) = p02 a b := by
  funext m; fin_cases m <;> simp [pl, p02]
theorem pl12 (a b : Fin q) : (pl 1 2 a b : Cube q 4) = p12 a b := by
  funext m; fin_cases m <;> simp [pl, p12]

section
variable {F : Finset (Cube q 4)} (h : Tri F)
include h

theorem hq0 : 0 < q := by have := h.q2; omega

theorem rect01 {a a' b b' : Fin q} (h1 : p01 a b' ∈ F) (h2 : p01 a' b ∈ F) : p01 a b ∈ F := by
  rw [← pl01] at *; exact rect h.q2 h.part h.irr (by decide) h1 h2
theorem rect02 {a a' b b' : Fin q} (h1 : p02 a b' ∈ F) (h2 : p02 a' b ∈ F) : p02 a b ∈ F := by
  rw [← pl02] at *; exact rect h.q2 h.part h.irr (by decide) h1 h2
theorem rect12 {a a' b b' : Fin q} (h1 : p12 a b' ∈ F) (h2 : p12 a' b ∈ F) : p12 a b ∈ F := by
  rw [← pl12] at *; exact rect h.q2 h.part h.irr (by decide) h1 h2

theorem twofix_forms {s : Cube q 4} (hs : s ∈ F) (hD : TwoFix s) :
    (∃ a b, s = p01 a b) ∨ (∃ a c, s = p02 a c) ∨ (∃ b c, s = p12 b c) := by
  have h2 := nstar_of_twofix hD
  have h3 := h.tri s hs hD
  rw [nstar_eq, h3] at h2
  rcases h0 : s 0 with _ | a <;> rcases h1 : s 1 with _ | b <;> rcases h2' : s 2 with _ | c
  all_goals (try (exfalso; rw [h0, h1, h2'] at h2; simp at h2; done))
  · right; right; exact ⟨b, c, funext fun m => by fin_cases m <;> simp [p12, h0, h1, h2', h3]⟩
  · right; left; exact ⟨a, c, funext fun m => by fin_cases m <;> simp [p02, h0, h1, h2', h3]⟩
  · left; exact ⟨a, b, funext fun m => by fin_cases m <;> simp [p01, h0, h1, h2', h3]⟩

/-- In the triangle frame, the part containing a point x has one of eight shapes. -/
theorem shape {s : Cube q 4} (hs : s ∈ F) {x0 x1 x2 x3 : Fin q}
    (hx : (![x0, x1, x2, x3] : Fin 4 → Fin q) ∈ s.pts) :
    s = ![some x0, some x1, some x2, some x3] ∨ s = ![none, some x1, some x2, some x3] ∨
    s = ![some x0, none, some x2, some x3] ∨ s = ![some x0, some x1, none, some x3] ∨
    s = ![some x0, some x1, some x2, none] ∨ s = ![some x0, some x1, none, none] ∨
    s = ![some x0, none, some x2, none] ∨ s = ![none, some x1, some x2, none] := by
  have hn := nstar_le_two h.q2 h.part h.irr h.tight hs
  rw [nstar_eq] at hn
  have hm := mem_pts.mp hx
  have e0 : s 0 = none ∨ s 0 = some x0 := hm 0
  have e1 : s 1 = none ∨ s 1 = some x1 := hm 1
  have e2 : s 2 = none ∨ s 2 = some x2 := hm 2
  have e3 : s 3 = none ∨ s 3 = some x3 := hm 3
  have hseq : s = ![s 0, s 1, s 2, s 3] := by funext m; fin_cases m <;> rfl
  rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
    rcases e3 with e3 | e3 <;> rw [e0, e1, e2, e3] at hn hseq <;> simp at hn <;> subst hseq
  all_goals first
    | (simp; done)
    | (exfalso; have := h.tri _ hs (twofix_of_nstar (by rw [nstar_eq]; simp)); simp at this)

noncomputable def A0 (F : Finset (Cube q 4)) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun a => ∃ b, p01 a b ∈ F)
noncomputable def B0 (F : Finset (Cube q 4)) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun a => ∃ c, p02 a c ∈ F)
noncomputable def A1 (F : Finset (Cube q 4)) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun b => ∃ a, p01 a b ∈ F)
noncomputable def B1 (F : Finset (Cube q 4)) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun b => ∃ c, p12 b c ∈ F)
noncomputable def A2 (F : Finset (Cube q 4)) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun c => ∃ a, p02 a c ∈ F)
noncomputable def B2 (F : Finset (Cube q 4)) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun c => ∃ b, p12 b c ∈ F)

omit h in
theorem mem_A0 {a : Fin q} : a ∈ A0 F ↔ ∃ b, p01 a b ∈ F := by simp [A0]
omit h in
theorem mem_B0 {a : Fin q} : a ∈ B0 F ↔ ∃ c, p02 a c ∈ F := by simp [B0]
omit h in
theorem mem_A1 {b : Fin q} : b ∈ A1 F ↔ ∃ a, p01 a b ∈ F := by simp [A1]
omit h in
theorem mem_B1 {b : Fin q} : b ∈ B1 F ↔ ∃ c, p12 b c ∈ F := by simp [B1]
omit h in
theorem mem_A2 {c : Fin q} : c ∈ A2 F ↔ ∃ a, p02 a c ∈ F := by simp [A2]
omit h in
theorem mem_B2 {c : Fin q} : c ∈ B2 F ↔ ∃ b, p12 b c ∈ F := by simp [B2]

theorem dis0 {a : Fin q} (h1 : a ∈ A0 F) (h2 : a ∈ B0 F) : False := by
  obtain ⟨b, hb⟩ := mem_A0.1 h1
  obtain ⟨c, hc⟩ := mem_B0.1 h2
  exact clash (hq0 h) h.part hb hc (by intro e; have := congrFun e 1; simp [p01, p02] at this)
    (by intro m; fin_cases m <;> simp [p01, p02])
theorem dis1 {b : Fin q} (h1 : b ∈ A1 F) (h2 : b ∈ B1 F) : False := by
  obtain ⟨a, ha⟩ := mem_A1.1 h1
  obtain ⟨c, hc⟩ := mem_B1.1 h2
  exact clash (hq0 h) h.part ha hc (by intro e; have := congrFun e 0; simp [p01, p12] at this)
    (by intro m; fin_cases m <;> simp [p01, p12])
theorem dis2 {c : Fin q} (h1 : c ∈ A2 F) (h2 : c ∈ B2 F) : False := by
  obtain ⟨a, ha⟩ := mem_A2.1 h1
  obtain ⟨b, hb⟩ := mem_B2.1 h2
  exact clash (hq0 h) h.part ha hb (by intro e; have := congrFun e 0; simp [p02, p12] at this)
    (by intro m; fin_cases m <;> simp [p02, p12])

theorem ne01 : ∃ a b, p01 a b ∈ F := by
  obtain ⟨s, hs, hD, hs2⟩ := h.ns 2
  rcases twofix_forms h hs hD with ⟨a, b, rfl⟩ | ⟨a, c, rfl⟩ | ⟨b, c, rfl⟩
  · exact ⟨a, b, hs⟩
  · simp [p02] at hs2
  · simp [p12] at hs2
theorem ne02 : ∃ a c, p02 a c ∈ F := by
  obtain ⟨s, hs, hD, hs2⟩ := h.ns 1
  rcases twofix_forms h hs hD with ⟨a, b, rfl⟩ | ⟨a, c, rfl⟩ | ⟨b, c, rfl⟩
  · simp [p01] at hs2
  · exact ⟨a, c, hs⟩
  · simp [p12] at hs2
theorem ne12 : ∃ b c, p12 b c ∈ F := by
  obtain ⟨s, hs, hD, hs2⟩ := h.ns 0
  rcases twofix_forms h hs hD with ⟨a, b, rfl⟩ | ⟨a, c, rfl⟩ | ⟨b, c, rfl⟩
  · simp [p01] at hs2
  · simp [p02] at hs2
  · exact ⟨b, c, hs⟩

theorem line0 {y1 y2 e : Fin q} (ht : (![none, some y1, some y2, some e] : Cube q 4) ∈ F) :
    y1 ∉ A1 F ∧ y2 ∉ A2 F ∧ ¬ (y1 ∈ B1 F ∧ y2 ∈ B2 F) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := mem_A1.1 h1
    exact clash (hq0 h) h.part ha ht (by intro e; have := congrFun e 0; simp [p01] at this)
      (by intro m; fin_cases m <;> simp [p01])
  · obtain ⟨a, ha⟩ := mem_A2.1 h2
    exact clash (hq0 h) h.part ha ht (by intro e; have := congrFun e 0; simp [p02] at this)
      (by intro m; fin_cases m <;> simp [p02])
  · obtain ⟨c, hc⟩ := mem_B1.1 h1
    obtain ⟨b, hb⟩ := mem_B2.1 h2
    have := rect12 h hc hb
    exact clash (hq0 h) h.part this ht (by intro e; have := congrFun e 3; simp [p12] at this)
      (by intro m; fin_cases m <;> simp [p12])

theorem line1 {y0 y2 e : Fin q} (ht : (![some y0, none, some y2, some e] : Cube q 4) ∈ F) :
    y0 ∉ A0 F ∧ y2 ∉ B2 F ∧ ¬ (y0 ∈ B0 F ∧ y2 ∈ A2 F) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := mem_A0.1 h1
    exact clash (hq0 h) h.part hb ht (by intro e; have := congrFun e 3; simp [p01] at this)
      (by intro m; fin_cases m <;> simp [p01])
  · obtain ⟨b, hb⟩ := mem_B2.1 h2
    exact clash (hq0 h) h.part hb ht (by intro e; have := congrFun e 3; simp [p12] at this)
      (by intro m; fin_cases m <;> simp [p12])
  · obtain ⟨c, hc⟩ := mem_B0.1 h1
    obtain ⟨a, ha⟩ := mem_A2.1 h2
    have := rect02 h hc ha
    exact clash (hq0 h) h.part this ht (by intro e; have := congrFun e 3; simp [p02] at this)
      (by intro m; fin_cases m <;> simp [p02])

theorem line2 {y0 y1 e : Fin q} (ht : (![some y0, some y1, none, some e] : Cube q 4) ∈ F) :
    y0 ∉ B0 F ∧ y1 ∉ B1 F ∧ ¬ (y0 ∈ A0 F ∧ y1 ∈ A1 F) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := mem_B0.1 h1
    exact clash (hq0 h) h.part hc ht (by intro e; have := congrFun e 3; simp [p02] at this)
      (by intro m; fin_cases m <;> simp [p02])
  · obtain ⟨c, hc⟩ := mem_B1.1 h2
    exact clash (hq0 h) h.part hc ht (by intro e; have := congrFun e 3; simp [p12] at this)
      (by intro m; fin_cases m <;> simp [p12])
  · obtain ⟨b, hb⟩ := mem_A0.1 h1
    obtain ⟨a, ha⟩ := mem_A1.1 h2
    have := rect01 h hb ha
    exact clash (hq0 h) h.part this ht (by intro e; have := congrFun e 3; simp [p01] at this)
      (by intro m; fin_cases m <;> simp [p01])

theorem cnt2_le : cnt F 2 ≤ (A0 F).card * (A1 F).card + (B0 F).card * (A2 F).card +
    (B1 F).card * (B2 F).card := by
  classical
  set X := (A0 F ×ˢ A1 F).image (fun p => p01 p.1 p.2)
  set Y := (B0 F ×ˢ A2 F).image (fun p => p02 p.1 p.2)
  set Z := (B1 F ×ˢ B2 F).image (fun p => p12 p.1 p.2)
  have hsub : F.filter (fun s => nstar s = 2) ⊆ X ∪ Y ∪ Z := by
    intro s hs
    obtain ⟨hsF, hs2⟩ := Finset.mem_filter.mp hs
    rcases twofix_forms h hsF (twofix_of_nstar hs2) with ⟨a, b, rfl⟩ | ⟨a, c, rfl⟩ | ⟨b, c, rfl⟩
    · apply Finset.mem_union_left; apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨mem_A0.2 ⟨b, hsF⟩, mem_A1.2 ⟨a, hsF⟩⟩, rfl⟩
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr
        ⟨mem_B0.2 ⟨c, hsF⟩, mem_A2.2 ⟨a, hsF⟩⟩, rfl⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_product.mpr
        ⟨mem_B1.2 ⟨c, hsF⟩, mem_B2.2 ⟨b, hsF⟩⟩, rfl⟩
  have e0 : cnt F 2 ≤ (X ∪ Y ∪ Z).card := Finset.card_le_card hsub
  have e1 := Finset.card_union_le (X ∪ Y) Z
  have e2 := Finset.card_union_le X Y
  have e3 : X.card ≤ (A0 F).card * (A1 F).card := by
    rw [← Finset.card_product]; exact Finset.card_image_le
  have e4 : Y.card ≤ (B0 F).card * (A2 F).card := by
    rw [← Finset.card_product]; exact Finset.card_image_le
  have e5 : Z.card ≤ (B1 F).card * (B2 F).card := by
    rw [← Finset.card_product]; exact Finset.card_image_le
  omega

/-- Fibre version of "every point lies in some part" (a part with fixed pair {1,2} serves as the
part outside the fibre). -/
theorem fib0 (c : Cube q 4) (i : Fin 4) (hci : c i = none) (hi0 : i ≠ 0) (hc0 : c 0 ≠ none)
    (hall : ∀ b, Function.update c i (some b) ∈ F) : False := by
  obtain ⟨b, cc, hbc⟩ := ne12 h
  apply fiber_reducible h.q2 h.irr c i hci hall
  refine ⟨p12 b cc, hbc, fun b' e => hc0 ?_⟩
  have := congrFun e 0
  rw [Function.update_of_ne (Ne.symm hi0)] at this
  rw [← this]; simp [p12]

/-- (T5): some coordinate has an unused value. -/
theorem T5 : (∃ a, a ∉ A0 F ∧ a ∉ B0 F) ∨ (∃ b, b ∉ A1 F ∧ b ∉ B1 F) ∨
    (∃ c, c ∉ A2 F ∧ c ∉ B2 F) := by
  by_contra hc
  simp only [not_or, not_exists, not_and, not_not] at hc
  obtain ⟨hZ0, hZ1, hZ2⟩ := hc
  obtain ⟨s, hs, hs3⟩ := h.tight 3
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hs3
  have hx := pt_mem s d
  set x := pt s d
  have hpt : ∀ e, (![some (x 0), some (x 1), some (x 2), some e] : Cube q 4) ∈ F := by
    intro e
    obtain ⟨t, ht, hyt⟩ := h.part.2 (Function.update x 3 e)
    have ht3 := cover_update_some h.part hs hd hx ht e hyt
    have hy : Function.update x 3 e = ![x 0, x 1, x 2, e] := by
      funext m; fin_cases m <;> simp [Function.update]
    rw [hy] at hyt
    rcases shape h ht hyt with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 <;> subst e1
    · exact ht
    · exfalso
      obtain ⟨n1, n2, n3⟩ := line0 h ht
      exact n3 ⟨hZ1 _ n1, hZ2 _ n2⟩
    · exfalso
      obtain ⟨n1, n2, n3⟩ := line1 h ht
      exact n3 ⟨hZ0 _ n1, by_contra fun hA => n2 (hZ2 _ hA)⟩
    · exfalso
      obtain ⟨n1, n2, n3⟩ := line2 h ht
      exact n3 ⟨by_contra fun hA => n1 (hZ0 _ hA), by_contra fun hA => n2 (hZ1 _ hA)⟩
    all_goals simp at ht3
  apply fib0 h (![some (x 0), some (x 1), some (x 2), none]) 3 rfl (by decide) (by simp)
  intro b
  have : Function.update (![some (x 0), some (x 1), some (x 2), none] : Cube q 4) 3 (some b) =
      ![some (x 0), some (x 1), some (x 2), some b] := by
    funext m; fin_cases m <;> simp [Function.update]
  rw [this]; exact hpt b

end

/-! ## Numerical lemmas -/

theorem card_two {X Y : Finset (Fin q)} (hd : ∀ a, a ∈ X → a ∈ Y → False) :
    X.card + Y.card ≤ q := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hd)]
  exact (Finset.card_le_univ _).trans (by simp)

theorem card_two' {X Y : Finset (Fin q)} (hd : ∀ a, a ∈ X → a ∈ Y → False)
    (hz : ∃ a, a ∉ X ∧ a ∉ Y) : X.card + Y.card + 1 ≤ q := by
  classical
  obtain ⟨a, ha1, ha2⟩ := hz
  have hsub : X ∪ Y ⊆ Finset.univ.erase a := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hx with h | h
    · exact ha1 h
    · exact ha2 h
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hd)] at this
  have := a.pos
  omega

/-- If one coordinate has an unused value: PX + QY + RS ≤ q(q−1). -/
theorem num_mid (q P Q X Y R S : ℤ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (h1 : P + Q ≤ q - 1) (h2 : X + R ≤ q) (h3 : Y + S ≤ q) :
    P * X + Q * Y + R * S ≤ q * (q - 1) := by
  rcases le_total Y X with h | h
  · nlinarith [mul_nonneg hQ (sub_nonneg.mpr h), mul_nonneg (by linarith : (0:ℤ) ≤ q - 1 - P - Q)
      (by linarith : (0:ℤ) ≤ X), mul_nonneg hR (by linarith : (0:ℤ) ≤ q - 1 - S),
      mul_nonneg (by linarith : (0:ℤ) ≤ q - X - R) (by linarith : (0:ℤ) ≤ q - 1)]
  · nlinarith [mul_nonneg hP (sub_nonneg.mpr h), mul_nonneg (by linarith : (0:ℤ) ≤ q - 1 - P - Q)
      (by linarith : (0:ℤ) ≤ Y), mul_nonneg hS (by linarith : (0:ℤ) ≤ q - 1 - R),
      mul_nonneg (by linarith : (0:ℤ) ≤ q - Y - S) (by linarith : (0:ℤ) ≤ q - 1)]

/-- Transfer to the frame. -/
theorem tri_frame (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F) (hR : ¬ Reducible F)
    (hT : Tight F) (k : Fin 4) (hk : ∀ s ∈ F, TwoFix s → s k = none)
    (hns : ∀ c, ∃ s ∈ F, TwoFix s ∧ s c = none) : Tri (pf (Equiv.swap k 3) F) where
  q2 := hq
  part := part_pf _ hP
  irr := irr_pf _ hR
  tight := tight_pf _ hT
  tri := by
    intro s hs hD
    have h1 := hk _ (mem_pf.mp hs) (twofix_comp _ hD)
    simpa using h1
  ns := by
    intro c
    obtain ⟨t, ht, hD, htc⟩ := hns (Equiv.swap k 3 c)
    exact ⟨t ∘ Equiv.swap k 3, comp_mem_pf ht, twofix_comp _ hD, by simpa using htc⟩

theorem tri_a2_mid {F : Finset (Cube q 4)} (h : Tri F) : cnt F 2 ≤ q * (q - 1) := by
  have c0 := card_two (fun _ => dis0 h)
  have c1 := card_two (fun _ => dis1 h)
  have c2 := card_two (fun _ => dis2 h)
  have hA := cnt2_le h
  obtain ⟨a, b, hab⟩ := ne01 h
  obtain ⟨a', c, hac⟩ := ne02 h
  obtain ⟨b', c', hbc⟩ := ne12 h
  have pA0 : 1 ≤ (A0 F).card := Finset.card_pos.mpr ⟨a, mem_A0.2 ⟨b, hab⟩⟩
  have pA1 : 1 ≤ (A1 F).card := Finset.card_pos.mpr ⟨b, mem_A1.2 ⟨a, hab⟩⟩
  have pB0 : 1 ≤ (B0 F).card := Finset.card_pos.mpr ⟨a', mem_B0.2 ⟨c, hac⟩⟩
  have pA2 : 1 ≤ (A2 F).card := Finset.card_pos.mpr ⟨c, mem_A2.2 ⟨a', hac⟩⟩
  have pB1 : 1 ≤ (B1 F).card := Finset.card_pos.mpr ⟨b', mem_B1.2 ⟨c', hbc⟩⟩
  have pB2 : 1 ≤ (B2 F).card := Finset.card_pos.mpr ⟨c', mem_B2.2 ⟨b', hbc⟩⟩
  have key : ((A0 F).card * (A1 F).card + (B0 F).card * (A2 F).card +
      (B1 F).card * (B2 F).card : ℤ) ≤ q * (q - 1) := by
    rcases T5 h with hz | hz | hz
    · have := card_two' (fun _ => dis0 h) hz
      have := num_mid q (A0 F).card (B0 F).card (A1 F).card (A2 F).card (B1 F).card (B2 F).card
        (by positivity) (by positivity) (by exact_mod_cast pA1) (by exact_mod_cast pA2)
        (by positivity) (by positivity) (by push_cast; omega) (by push_cast; omega)
        (by push_cast; omega)
      linarith
    · have := card_two' (fun _ => dis1 h) hz
      have := num_mid q (A1 F).card (B1 F).card (A0 F).card (B2 F).card (B0 F).card (A2 F).card
        (by positivity) (by positivity) (by exact_mod_cast pA0) (by exact_mod_cast pB2)
        (by positivity) (by positivity) (by push_cast; omega) (by push_cast; omega)
        (by push_cast; omega)
      linarith
    · have := card_two' (fun _ => dis2 h) hz
      have := num_mid q (A2 F).card (B2 F).card (B0 F).card (B1 F).card (A0 F).card (A1 F).card
        (by positivity) (by positivity) (by exact_mod_cast pB0) (by exact_mod_cast pB1)
        (by positivity) (by positivity) (by push_cast; omega) (by push_cast; omega)
        (by push_cast; omega)
      linarith
  have hq1 : 1 ≤ q := by have := h.q2; omega
  have : ((cnt F 2 : ℕ) : ℤ) ≤ ((q * (q - 1) : ℕ) : ℤ) := by
    push_cast [hq1]; linarith
  exact_mod_cast this

/-- All cases: a_2 ≤ q(q − 1). -/
theorem a2_mid (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F) (hR : ¬ Reducible F)
    (hT : Tight F) : cnt F 2 ≤ q * (q - 1) := by
  by_cases hst : ∃ c, ∀ s ∈ F, TwoFix s → s c ≠ none
  · obtain ⟨c, hc⟩ := hst
    exact star_cnt_le hq hP hR c hc
  · push Not at hst
    rcases star_or_triangle (by omega) hP with ⟨c, hc⟩ | ⟨k, hk⟩
    · obtain ⟨s, hsF, hD, hsc⟩ := hst c
      exact absurd hsc (hc s hsF hD)
    · have h := tri_frame hq hP hR hT k hk hst
      have := tri_a2_mid h
      rwa [cnt_pf] at this

end SubcubeFour.Main

open SubcubeFour.Main in
/-- **An intermediate lower bound**: for q ≥ 2 and a tight irreducible subcube partition F of
{0,…,q−1}^4, `2q² − q ≤ |F|`. -/
theorem card_lower2 (q : ℕ) (hq : 2 ≤ q) (F : Finset (Cube q 4)) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) : 2 * q ^ 2 - q ≤ F.card := by
  have hF : ∀ s ∈ F, nstar s ≤ 2 := fun s hs => nstar_le_two hq hP hR hT hs
  have hV := SubcubeFour.Volume.vol_eq hP hF
  have hC := SubcubeFour.Volume.card_eq hF
  have hA := a2_mid hq hP hR hT
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hV' : (cnt F 0 : ℤ) + (p + 1) * cnt F 1 + (p + 1) ^ 2 * cnt F 2 = (p + 1) ^ 4 := by
    exact_mod_cast hV
  have hC' : (F.card : ℤ) = cnt F 0 + cnt F 1 + cnt F 2 := by exact_mod_cast hC
  have hA' : (cnt F 2 : ℤ) ≤ (p + 1) * p := by
    have : cnt F 2 ≤ (p + 1) * p := by simpa using hA
    exact_mod_cast this
  have h0 : (0 : ℤ) ≤ cnt F 0 := by positivity
  have key : ((p : ℤ) + 1) * (2 * (p + 1) ^ 2 - (p + 1)) ≤ ((p : ℤ) + 1) * F.card := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ p * (p + 1) by positivity)
        (show (0 : ℤ) ≤ (p + 1) * p - cnt F 2 by linarith),
      mul_nonneg (show (0 : ℤ) ≤ p by linarith) h0]
  have hz : (2 * (p + 1) ^ 2 - (p + 1) : ℤ) ≤ F.card :=
    le_of_mul_le_mul_left key (by positivity)
  have h2q : (p + 1) ≤ 2 * (p + 1) ^ 2 := by nlinarith
  zify [h2q]
  linarith

#print axioms card_lower2

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure SubcubeFour.Bound

namespace SubcubeFour.Main

variable {q : ℕ}

/-! ## Geometry of (T7): an abstract grid lemma -/

structure Grid (q : ℕ) where
  U : Fin q → Fin q → Prop
  Pt : Fin q → Fin q → Fin q → Prop
  Col : Fin q → Fin q → Prop
  Row : Fin q → Fin q → Prop
  E : Fin q → Fin q → Prop
  A1 : Fin q → Prop
  A2 : Fin q → Prop
  cov : ∀ y1 y2 d, E y1 y2 ∨ U y1 y2 ∨ Pt y1 y2 d ∨ Col y1 d ∨ Row y2 d
  E1 : ∀ y1 y2, E y1 y2 → ¬ A1 y1
  E2 : ∀ y1 y2, E y1 y2 → ¬ A2 y2
  ColA : ∀ y1 d, Col y1 d → A1 y1
  RowA : ∀ y2 d, Row y2 d → A2 y2
  ColU : ∀ y1 y2 d, Col y1 d → ¬ U y1 y2
  RowU : ∀ y1 y2 d, Row y2 d → ¬ U y1 y2
  CR : ∀ a c d, Col a d → Row c d → False
  fCol : ∀ y1, ¬ ∀ d, Col y1 d
  fRow : ∀ y2, ¬ ∀ d, Row y2 d
  fPt2 : ∀ y1 d, ¬ ∀ y2, Pt y1 y2 d
  fPt1 : ∀ y2 d, ¬ ∀ y1, Pt y1 y2 d
  fPt3 : ∀ y1 y2, ¬ ∀ d, Pt y1 y2 d
  fU2 : ∀ y1, ¬ ∀ y2, U y1 y2
  fU1 : ∀ y2, ¬ ∀ y1, U y1 y2
  nA1 : ∃ a, A1 a
  nA2 : ∃ c, A2 c

/-- Swapping coordinates 1 and 2. -/
def Grid.T (G : Grid q) : Grid q where
  U y2 y1 := G.U y1 y2
  Pt y2 y1 d := G.Pt y1 y2 d
  Col := G.Row
  Row := G.Col
  E y2 y1 := G.E y1 y2
  A1 := G.A2
  A2 := G.A1
  cov y2 y1 d := by
    rcases G.cov y1 y2 d with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  E1 y2 y1 h := G.E2 y1 y2 h
  E2 y2 y1 h := G.E1 y1 y2 h
  ColA := G.RowA
  RowA := G.ColA
  ColU y2 y1 d h := G.RowU y1 y2 d h
  RowU y2 y1 d h := G.ColU y1 y2 d h
  CR a c d h1 h2 := G.CR c a d h2 h1
  fCol := G.fRow
  fRow := G.fCol
  fPt2 y2 d := G.fPt1 y2 d
  fPt1 y1 d := G.fPt2 y1 d
  fPt3 y2 y1 := G.fPt3 y1 y2
  fU2 y2 := G.fU1 y2
  fU1 y1 := G.fU2 y1
  nA1 := G.nA2
  nA2 := G.nA1

/-- There is a usable row (a row with a value in A2 that does not meet U). -/
theorem grid_row (G : Grid q) : ∃ c, G.A2 c ∧ ∀ y1, ¬ G.U y1 c := by
  by_contra hno
  push Not at hno
  have noRow : ∀ c d, ¬ G.Row c d := fun c d hr => by
    obtain ⟨y1, hu⟩ := hno c (G.RowA c d hr)
    exact G.RowU y1 c d hr hu
  by_cases hcol : ∃ a, G.A1 a ∧ ∀ y2, ¬ G.U a y2
  · obtain ⟨a, ha, hau⟩ := hcol
    apply G.fCol a
    intro d
    by_contra hnc
    apply G.fPt2 a d
    intro y2
    rcases G.cov a y2 d with h | h | h | h | h
    · exact absurd ha (G.E1 _ _ h)
    · exact absurd h (hau y2)
    · exact h
    · exact absurd h hnc
    · exact absurd h (noRow _ _)
  · push Not at hcol
    obtain ⟨a, ha⟩ := G.nA1
    apply G.fU2 a
    intro y2
    by_contra hnu
    apply G.fPt3 a y2
    intro d
    rcases G.cov a y2 d with h | h | h | h | h
    · exact absurd ha (G.E1 _ _ h)
    · exact absurd h hnu
    · exact h
    · obtain ⟨y2', hu⟩ := hcol a ha
      exact absurd hu (G.ColU a y2' d h)
    · exact absurd h (noRow _ _)

theorem grid_col (G : Grid q) : ∃ a, G.A1 a ∧ ∀ y2, ¬ G.U a y2 := grid_row G.T

/-- In each slice, the cells of a usable row (or column) outside A1 (or A2) are all points. -/
theorem grid_slice (G : Grid q) (d : Fin q) :
    (∃ c, ∀ y1, ¬ G.A1 y1 → G.Pt y1 c d) ∨ (∃ a, ∀ y2, ¬ G.A2 y2 → G.Pt a y2 d) := by
  by_cases hr : ∃ c, G.Row c d
  · right
    obtain ⟨a, ha, hau⟩ := grid_col G
    obtain ⟨c, hc⟩ := hr
    refine ⟨a, fun y2 hy2 => ?_⟩
    rcases G.cov a y2 d with h | h | h | h | h
    · exact absurd ha (G.E1 _ _ h)
    · exact absurd h (hau y2)
    · exact h
    · exact (G.CR a c d h hc).elim
    · exact absurd (G.RowA _ _ h) hy2
  · left
    obtain ⟨c, hc, hcu⟩ := grid_row G
    refine ⟨c, fun y1 hy1 => ?_⟩
    rcases G.cov y1 c d with h | h | h | h | h
    · exact absurd hc (G.E2 _ _ h)
    · exact absurd h (hcu y1)
    · exact h
    · exact absurd (G.ColA _ _ h) hy1
    · exact absurd ⟨c, h⟩ hr

/-! ## The grid in the triangle frame -/

section
variable {F : Finset (Cube q 4)} (h : Tri F)
include h

omit h in
theorem upd_eq (v0 v1 v2 v3 : Option (Fin q)) (i : Fin 4) (b : Fin q) :
    Function.update (![v0, v1, v2, v3] : Cube q 4) i (some b) =
      ![if i = 0 then some b else v0, if i = 1 then some b else v1,
        if i = 2 then some b else v2, if i = 3 then some b else v3] := by
  funext m; fin_cases m <;> fin_cases i <;> simp [Function.update]

def mkGrid (z : Fin q) (hzA : z ∉ A0 F) (hzB : z ∉ B0 F) (hZ1 : ∀ b, b ∈ A1 F ∨ b ∈ B1 F)
    (hZ2 : ∀ c, c ∈ A2 F ∨ c ∈ B2 F) : Grid q where
  U y1 y2 := (![some z, some y1, some y2, none] : Cube q 4) ∈ F
  Pt y1 y2 d := (![some z, some y1, some y2, some d] : Cube q 4) ∈ F
  Col y1 d := (![some z, some y1, none, some d] : Cube q 4) ∈ F
  Row y2 d := (![some z, none, some y2, some d] : Cube q 4) ∈ F
  E y1 y2 := p12 y1 y2 ∈ F
  A1 b := b ∈ A1 F
  A2 c := c ∈ A2 F
  cov y1 y2 d := by
    obtain ⟨s, hs, hxs⟩ := h.part.2 ![z, y1, y2, d]
    rcases shape h hs hxs with e | e | e | e | e | e | e | e <;> subst e
    · exact Or.inr (Or.inr (Or.inl hs))
    · exfalso
      obtain ⟨n1, n2, n3⟩ := line0 h hs
      exact n3 ⟨(hZ1 y1).resolve_left n1, (hZ2 y2).resolve_left n2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
    · exact Or.inr (Or.inl hs)
    · exact absurd (mem_A0.2 ⟨y1, hs⟩) hzA
    · exact absurd (mem_B0.2 ⟨y2, hs⟩) hzB
    · exact Or.inl hs
  E1 y1 y2 he ha := dis1 h ha (mem_B1.2 ⟨y2, he⟩)
  E2 y1 y2 he ha := dis2 h ha (mem_B2.2 ⟨y1, he⟩)
  ColA y1 d hc := (hZ1 y1).resolve_right (line2 h hc).2.1
  RowA y2 d hr := (hZ2 y2).resolve_right (line1 h hr).2.1
  ColU y1 y2 d hc hu := clash (hq0 h) h.part hc hu
    (by intro e; have := congrFun e 2; simp at this) (by intro m; fin_cases m <;> simp)
  RowU y1 y2 d hr hu := clash (hq0 h) h.part hr hu
    (by intro e; have := congrFun e 1; simp at this) (by intro m; fin_cases m <;> simp)
  CR a c d h1 h2 := clash (hq0 h) h.part h1 h2
    (by intro e; have := congrFun e 1; simp at this) (by intro m; fin_cases m <;> simp)
  fCol y1 hall := fib0 h ![some z, some y1, none, none] 3 rfl (by decide) (by simp)
    (fun b => by rw [upd_eq]; simpa using hall b)
  fRow y2 hall := fib0 h ![some z, none, some y2, none] 3 rfl (by decide) (by simp)
    (fun b => by rw [upd_eq]; simpa using hall b)
  fPt2 y1 d hall := fib0 h ![some z, some y1, none, some d] 2 rfl (by decide) (by simp)
    (fun b => by rw [upd_eq]; simpa using hall b)
  fPt1 y2 d hall := fib0 h ![some z, none, some y2, some d] 1 rfl (by decide) (by simp)
    (fun b => by rw [upd_eq]; simpa using hall b)
  fPt3 y1 y2 hall := fib0 h ![some z, some y1, some y2, none] 3 rfl (by decide) (by simp)
    (fun b => by rw [upd_eq]; simpa using hall b)
  fU2 y1 hall := fib0 h ![some z, some y1, none, none] 2 rfl (by decide) (by simp)
    (fun b => by rw [upd_eq]; simpa using hall b)
  fU1 y2 hall := fib0 h ![some z, none, some y2, none] 1 rfl (by decide) (by simp)
    (fun b => by rw [upd_eq]; simpa using hall b)
  nA1 := by obtain ⟨a, b, hab⟩ := ne01 h; exact ⟨b, mem_A1.2 ⟨a, hab⟩⟩
  nA2 := by obtain ⟨a, c, hac⟩ := ne02 h; exact ⟨c, mem_A2.2 ⟨a, hac⟩⟩

end

end SubcubeFour.Main

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure SubcubeFour.Bound

namespace SubcubeFour.Arith

/-- (T6), numerical inequality. -/
theorem T6 (q a1 b1 a2 b2 a3 b3 : ℤ) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2)
    (hb2 : 1 ≤ b2) (ha3 : 1 ≤ a3) (hb3 : 1 ≤ b3) (h1 : a1 + b1 ≤ q - 1)
    (h2 : a2 + b2 ≤ q - 1) (h3 : a3 + b3 ≤ q) :
    a1 * a2 + b1 * a3 + b2 * b3 ≤ (q - 1) ^ 2 := by
  rcases le_total b2 b1 with h | h
  · have e1 : b1 * a3 + b2 * b3 ≤ b1 * (q - 1) + b2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ b3 - 1) (by linarith : (0 : ℤ) ≤ b1 - b2),
        mul_nonneg (by linarith : (0 : ℤ) ≤ b1) (by linarith : (0 : ℤ) ≤ q - a3 - b3)]
    have e2 : a1 * a2 ≤ (q - 1 - b1) * (q - 1 - b2) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ q - 1 - b1 - a1) (by linarith : (0 : ℤ) ≤ a2),
        mul_nonneg (by linarith : (0 : ℤ) ≤ q - 1 - b1) (by linarith : (0 : ℤ) ≤ q - 1 - b2 - a2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ b2) (by linarith : (0 : ℤ) ≤ q - 2 - b1)]
  · have e1 : b1 * a3 + b2 * b3 ≤ b2 * (q - 1) + b1 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a3 - 1) (by linarith : (0 : ℤ) ≤ b2 - b1),
        mul_nonneg (by linarith : (0 : ℤ) ≤ b2) (by linarith : (0 : ℤ) ≤ q - a3 - b3)]
    have e2 : a1 * a2 ≤ (q - 1 - b1) * (q - 1 - b2) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ q - 1 - b1 - a1) (by linarith : (0 : ℤ) ≤ a2),
        mul_nonneg (by linarith : (0 : ℤ) ≤ q - 1 - b1) (by linarith : (0 : ℤ) ≤ q - 1 - b2 - a2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ b1) (by linarith : (0 : ℤ) ≤ q - 2 - b2)]

/-- (T7), numerical inequality. -/
theorem T7 (q a1 b1 z a2 a3 : ℤ) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (hz : 1 ≤ z)
    (hsum : a1 + b1 + z = q) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha2q : a2 ≤ q - 1)
    (ha3q : a3 ≤ q - 1) :
    a1 * a2 + b1 * a3 + (q - a2) * (q - a3) - (q - 1) ^ 2 ≤ z * (q - max a2 a3) := by
  rcases le_total a3 a2 with h | h
  · rw [max_eq_left h]
    have e1 : a1 * a2 + b1 * a3 ≤ (q - z - 1) * a2 + a3 := by
      have ha1' : a1 = q - z - b1 := by linarith
      subst ha1'
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ b1 - 1) (by linarith : (0 : ℤ) ≤ a2 - a3)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ z - 1) (by linarith : (0 : ℤ) ≤ q),
      mul_nonneg (by linarith : (0 : ℤ) ≤ a3 - 1) (by linarith : (0 : ℤ) ≤ q - 1 - a2)]
  · rw [max_eq_right h]
    have e1 : a1 * a2 + b1 * a3 ≤ a2 + (q - z - 1) * a3 := by
      have hb1' : b1 = q - z - a1 := by linarith
      subst hb1'
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a1 - 1) (by linarith : (0 : ℤ) ≤ a3 - a2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ z - 1) (by linarith : (0 : ℤ) ≤ q),
      mul_nonneg (by linarith : (0 : ℤ) ≤ a2 - 1) (by linarith : (0 : ℤ) ≤ q - 1 - a3)]

end SubcubeFour.Arith

namespace SubcubeFour.Main

variable {q : ℕ}

/-! ## Counting points -/

noncomputable def ptS (F : Finset (Cube q 4)) : Finset (Fin 4 → Fin q) :=
  by classical exact Finset.univ.filter (fun x => (fun i => some (x i) : Cube q 4) ∈ F)

theorem mem_ptS {F : Finset (Cube q 4)} {x : Fin 4 → Fin q} :
    x ∈ ptS F ↔ (fun i => some (x i) : Cube q 4) ∈ F := by simp [ptS]

theorem ptS_le (F : Finset (Cube q 4)) : (ptS F).card ≤ cnt F 0 := by
  classical
  unfold cnt
  apply Finset.card_le_card_of_injOn (fun x => (fun i => some (x i) : Cube q 4))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨mem_ptS.1 hx, by rw [nstar_eq]; simp⟩
  · intro x _ y _ hxy
    funext i
    have := congrFun hxy i
    simpa using this

theorem card_compl' (X : Finset (Fin q)) : Xᶜ.card = q - X.card := by
  classical
  rw [Finset.card_compl, Fintype.card_fin]

section
variable {F : Finset (Cube q 4)} (h : Tri F)
include h

theorem slice_bound (z : Fin q) (hzA : z ∉ A0 F) (hzB : z ∉ B0 F)
    (hZ1 : ∀ b, b ∈ A1 F ∨ b ∈ B1 F) (hZ2 : ∀ c, c ∈ A2 F ∨ c ∈ B2 F) (d : Fin q) :
    q - max (A1 F).card (A2 F).card ≤ ((ptS F).filter (fun x => x 0 = z ∧ x 3 = d)).card := by
  classical
  rcases grid_slice (mkGrid h z hzA hzB hZ1 hZ2) d with ⟨c, hc⟩ | ⟨a, ha⟩
  · have : q - (A1 F).card ≤ ((ptS F).filter (fun x => x 0 = z ∧ x 3 = d)).card := by
      rw [← card_compl']
      apply Finset.card_le_card_of_injOn (fun y1 => (![z, y1, c, d] : Fin 4 → Fin q))
      · intro y1 hy1
        have hy1' : y1 ∉ A1 F := by simpa using hy1
        have hp := hc y1 hy1'
        refine Finset.mem_filter.mpr ⟨mem_ptS.2 ?_, by simp⟩
        have e : (fun i => some ((![z, y1, c, d] : Fin 4 → Fin q) i) : Cube q 4) =
            ![some z, some y1, some c, some d] := by funext m; fin_cases m <;> rfl
        show (fun i => some ((![z, y1, c, d] : Fin 4 → Fin q) i) : Cube q 4) ∈ F
        rw [e]; exact hp
      · intro y1 _ y1' _ e
        have := congrFun e 1
        simpa using this
    have hm : q - max (A1 F).card (A2 F).card ≤ q - (A1 F).card :=
      Nat.sub_le_sub_left (le_max_left _ _) q
    omega
  · have : q - (A2 F).card ≤ ((ptS F).filter (fun x => x 0 = z ∧ x 3 = d)).card := by
      rw [← card_compl']
      apply Finset.card_le_card_of_injOn (fun y2 => (![z, a, y2, d] : Fin 4 → Fin q))
      · intro y2 hy2
        have hy2' : y2 ∉ A2 F := by simpa using hy2
        have hp := ha y2 hy2'
        refine Finset.mem_filter.mpr ⟨mem_ptS.2 ?_, by simp⟩
        have e : (fun i => some ((![z, a, y2, d] : Fin 4 → Fin q) i) : Cube q 4) =
            ![some z, some a, some y2, some d] := by funext m; fin_cases m <;> rfl
        show (fun i => some ((![z, a, y2, d] : Fin 4 → Fin q) i) : Cube q 4) ∈ F
        rw [e]; exact hp
      · intro y2 _ y2' _ e
        have := congrFun e 2
        simpa using this
    have hm : q - max (A1 F).card (A2 F).card ≤ q - (A2 F).card :=
      Nat.sub_le_sub_left (le_max_right _ _) q
    omega

noncomputable def Z0 (F : Finset (Cube q 4)) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun a => a ∉ A0 F ∧ a ∉ B0 F)

omit h in
theorem mem_Z0 {F : Finset (Cube q 4)} {a : Fin q} : a ∈ Z0 F ↔ a ∉ A0 F ∧ a ∉ B0 F := by
  simp [Z0]

theorem ptS_ge (hZ1 : ∀ b, b ∈ A1 F ∨ b ∈ B1 F) (hZ2 : ∀ c, c ∈ A2 F ∨ c ∈ B2 F) :
    (Z0 F).card * q * (q - max (A1 F).card (A2 F).card) ≤ (ptS F).card := by
  classical
  have hfib := Finset.sum_card_fiberwise_eq_card_filter (ptS F)
    (Z0 F ×ˢ (Finset.univ : Finset (Fin q))) (fun x => (x 0, x 3))
  calc (Z0 F).card * q * (q - max (A1 F).card (A2 F).card)
      = ∑ _j ∈ Z0 F ×ˢ (Finset.univ : Finset (Fin q)), (q - max (A1 F).card (A2 F).card) := by
        simp [Finset.card_product]
    _ ≤ ∑ j ∈ Z0 F ×ˢ (Finset.univ : Finset (Fin q)),
        ((ptS F).filter (fun x => (x 0, x 3) = j)).card := by
        apply Finset.sum_le_sum
        rintro ⟨z, d⟩ hj
        have hz := mem_Z0.1 (Finset.mem_product.mp hj).1
        have := slice_bound h z hz.1 hz.2 hZ1 hZ2 d
        convert this using 3
        simp [Prod.ext_iff]
    _ = _ := hfib
    _ ≤ (ptS F).card := Finset.card_filter_le _ _

theorem card_Z0 : (Z0 F).card + (A0 F).card + (B0 F).card = q := by
  classical
  have e : Z0 F = (A0 F ∪ B0 F)ᶜ := by
    ext a; simp [mem_Z0]
  have hd : Disjoint (A0 F) (B0 F) := Finset.disjoint_left.mpr (fun _ => dis0 h)
  have h1 := card_compl' (A0 F ∪ B0 F)
  rw [← e, Finset.card_union_of_disjoint hd] at h1
  have h2 := card_two (fun _ => dis0 h)
  omega

omit h in
theorem card_two_eq {X Y : Finset (Fin q)} (hd : ∀ a, a ∈ X → a ∈ Y → False)
    (hc : ∀ a, a ∈ X ∨ a ∈ Y) : X.card + Y.card = q := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hd)]
  have : X ∪ Y = Finset.univ := Finset.eq_univ_of_forall (fun a => Finset.mem_union.mpr (hc a))
  rw [this, Finset.card_univ, Fintype.card_fin]

theorem pos_cards : 1 ≤ (A0 F).card ∧ 1 ≤ (B0 F).card ∧ 1 ≤ (A1 F).card ∧ 1 ≤ (B1 F).card ∧
    1 ≤ (A2 F).card ∧ 1 ≤ (B2 F).card := by
  obtain ⟨a, b, hab⟩ := ne01 h
  obtain ⟨a', c, hac⟩ := ne02 h
  obtain ⟨b', c', hbc⟩ := ne12 h
  exact ⟨Finset.card_pos.mpr ⟨a, mem_A0.2 ⟨b, hab⟩⟩, Finset.card_pos.mpr ⟨a', mem_B0.2 ⟨c, hac⟩⟩,
    Finset.card_pos.mpr ⟨b, mem_A1.2 ⟨a, hab⟩⟩, Finset.card_pos.mpr ⟨b', mem_B1.2 ⟨c', hbc⟩⟩,
    Finset.card_pos.mpr ⟨c, mem_A2.2 ⟨a', hac⟩⟩, Finset.card_pos.mpr ⟨c', mem_B2.2 ⟨b', hbc⟩⟩⟩

/-- (T7): only coordinate 0 has unused values. -/
theorem tri_T7 (hz : ∃ a, a ∉ A0 F ∧ a ∉ B0 F) (hZ1 : ∀ b, b ∈ A1 F ∨ b ∈ B1 F)
    (hZ2 : ∀ c, c ∈ A2 F ∨ c ∈ B2 F) : q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  obtain ⟨pA0, pB0, pA1, pB1, pA2, pB2⟩ := pos_cards h
  have hZ := card_Z0 h
  have pZ : 1 ≤ (Z0 F).card := by
    obtain ⟨a, ha⟩ := hz
    exact Finset.card_pos.mpr ⟨a, mem_Z0.2 ha⟩
  have e1 := card_two_eq (fun _ => dis1 h) hZ1
  have e2 := card_two_eq (fun _ => dis2 h) hZ2
  have hA := cnt2_le h
  have hpt := ptS_ge h hZ1 hZ2
  have hpl := ptS_le F
  have hmq : max (A1 F).card (A2 F).card ≤ q := by omega
  have hnum := SubcubeFour.Arith.T7 q (A0 F).card (B0 F).card (Z0 F).card (A1 F).card (A2 F).card
    (by exact_mod_cast pA0) (by exact_mod_cast pB0) (by exact_mod_cast pZ)
    (by push_cast; omega) (by exact_mod_cast pA1) (by exact_mod_cast pA2)
    (by push_cast; omega) (by push_cast; omega)
  have hq1 : 1 ≤ q := by omega
  -- to integers
  have hpt' : ((Z0 F).card : ℤ) * q * (q - max ((A1 F).card : ℤ) (A2 F).card) ≤ cnt F 0 := by
    have : (((Z0 F).card * q * (q - max (A1 F).card (A2 F).card) : ℕ) : ℤ) ≤ (cnt F 0 : ℤ) := by
      exact_mod_cast hpt.trans hpl
    push_cast [hmq] at this
    exact this
  have hA' : (cnt F 2 : ℤ) ≤ (A0 F).card * (A1 F).card + (B0 F).card * (A2 F).card +
      (q - (A1 F).card) * (q - (A2 F).card) := by
    have hB1 : ((B1 F).card : ℤ) = q - (A1 F).card := by push_cast; omega
    have hB2 : ((B2 F).card : ℤ) = q - (A2 F).card := by push_cast; omega
    rw [← hB1, ← hB2]; exact_mod_cast hA
  have hq0' : (0 : ℤ) ≤ q := by positivity
  have key : (q : ℤ) * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hA' hq0', mul_le_mul_of_nonneg_left hnum hq0']
  have : ((q * cnt F 2 : ℕ) : ℤ) ≤ ((cnt F 0 + q * (q - 1) ^ 2 : ℕ) : ℤ) := by
    push_cast [hq1]; exact key
  exact_mod_cast this

/-- (T6): coordinate 0 and also coordinate 1 or 2 have unused values. -/
theorem tri_T6 (hz : ∃ a, a ∉ A0 F ∧ a ∉ B0 F)
    (hz12 : (∃ b, b ∉ A1 F ∧ b ∉ B1 F) ∨ (∃ c, c ∉ A2 F ∧ c ∉ B2 F)) :
    cnt F 2 ≤ (q - 1) ^ 2 := by
  obtain ⟨pA0, pB0, pA1, pB1, pA2, pB2⟩ := pos_cards h
  have c0 := card_two' (fun _ => dis0 h) hz
  have c1 := card_two (fun _ => dis1 h)
  have c2 := card_two (fun _ => dis2 h)
  have hA := cnt2_le h
  have hq1 : 1 ≤ q := by omega
  have key : ((A0 F).card * (A1 F).card + (B0 F).card * (A2 F).card +
      (B1 F).card * (B2 F).card : ℤ) ≤ (q - 1) ^ 2 := by
    rcases hz12 with hz1 | hz2
    · have c1' := card_two' (fun _ => dis1 h) hz1
      exact SubcubeFour.Arith.T6 q (A0 F).card (B0 F).card (A1 F).card (B1 F).card (A2 F).card (B2 F).card
        (by exact_mod_cast pA0) (by exact_mod_cast pB0) (by exact_mod_cast pA1)
        (by exact_mod_cast pB1) (by exact_mod_cast pA2) (by exact_mod_cast pB2)
        (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
    · have c2' := card_two' (fun _ => dis2 h) hz2
      have := SubcubeFour.Arith.T6 q (B0 F).card (A0 F).card (A2 F).card (B2 F).card (A1 F).card
        (B1 F).card
        (by exact_mod_cast pB0) (by exact_mod_cast pA0) (by exact_mod_cast pA2)
        (by exact_mod_cast pB2) (by exact_mod_cast pA1) (by exact_mod_cast pB1)
        (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
      linarith
  have : ((cnt F 2 : ℕ) : ℤ) ≤ (((q - 1) ^ 2 : ℕ) : ℤ) := by
    push_cast [hq1]; linarith
  exact_mod_cast this

theorem tri_Z0 (hz : ∃ a, a ∉ A0 F ∧ a ∉ B0 F) : q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  by_cases hz12 : (∃ b, b ∉ A1 F ∧ b ∉ B1 F) ∨ (∃ c, c ∉ A2 F ∧ c ∉ B2 F)
  · have := tri_T6 h hz hz12
    calc q * cnt F 2 ≤ q * (q - 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ ≤ _ := Nat.le_add_left _ _
  · simp only [not_or, not_exists, not_and, not_not] at hz12
    obtain ⟨h1, h2⟩ := hz12
    exact tri_T7 h hz (fun b => (em (b ∈ A1 F)).imp id (h1 b))
      (fun c => (em (c ∈ A2 F)).imp id (h2 c))

theorem tri_perm (σ : Equiv.Perm (Fin 4)) (hσ : σ 3 = 3) : Tri (pf σ F) where
  q2 := h.q2
  part := part_pf _ h.part
  irr := irr_pf _ h.irr
  tight := tight_pf _ h.tight
  tri := by
    intro s hs hD
    have h1 := h.tri _ (mem_pf.mp hs) (twofix_comp _ hD)
    have h3 : σ.symm 3 = 3 := by rw [Equiv.symm_apply_eq]; exact hσ.symm
    simpa [h3] using h1
  ns := by
    intro c
    obtain ⟨t, ht, hD, htc⟩ := h.ns (σ c)
    exact ⟨t ∘ σ, comp_mem_pf ht, twofix_comp _ hD, by simpa using htc⟩

end

theorem z_swap01 {F : Finset (Cube q 4)} (hz : ∃ b, b ∉ A1 F ∧ b ∉ B1 F) :
    ∃ a, a ∉ A0 (pf (Equiv.swap 0 1) F) ∧ a ∉ B0 (pf (Equiv.swap 0 1) F) := by
  obtain ⟨b, h1, h2⟩ := hz
  refine ⟨b, fun ha => h1 ?_, fun hb => h2 ?_⟩
  · obtain ⟨b', hb'⟩ := mem_A0.1 ha
    have := mem_pf.mp hb'
    have e : p01 b b' ∘ (Equiv.swap (0 : Fin 4) 1).symm = p01 b' b := by
      funext m; fin_cases m <;> simp [p01, Equiv.swap_apply_def]
    rw [e] at this
    exact mem_A1.2 ⟨b', this⟩
  · obtain ⟨c, hc⟩ := mem_B0.1 hb
    have := mem_pf.mp hc
    have e : p02 b c ∘ (Equiv.swap (0 : Fin 4) 1).symm = p12 b c := by
      funext m; fin_cases m <;> simp [p02, p12, Equiv.swap_apply_def]
    rw [e] at this
    exact mem_B1.2 ⟨c, this⟩

theorem z_swap02 {F : Finset (Cube q 4)} (hz : ∃ c, c ∉ A2 F ∧ c ∉ B2 F) :
    ∃ a, a ∉ A0 (pf (Equiv.swap 0 2) F) ∧ a ∉ B0 (pf (Equiv.swap 0 2) F) := by
  obtain ⟨c, h1, h2⟩ := hz
  refine ⟨c, fun ha => h2 ?_, fun hb => h1 ?_⟩
  · obtain ⟨b, hb⟩ := mem_A0.1 ha
    have := mem_pf.mp hb
    have e : p01 c b ∘ (Equiv.swap (0 : Fin 4) 2).symm = p12 b c := by
      funext m; fin_cases m <;> simp [p01, p12, Equiv.swap_apply_def]
    rw [e] at this
    exact mem_B2.2 ⟨b, this⟩
  · obtain ⟨c', hc⟩ := mem_B0.1 hb
    have := mem_pf.mp hc
    have e : p02 c c' ∘ (Equiv.swap (0 : Fin 4) 2).symm = p02 c' c := by
      funext m; fin_cases m <;> simp [p02, Equiv.swap_apply_def]
    rw [e] at this
    exact mem_A2.2 ⟨c', this⟩

theorem tri_final {F : Finset (Cube q 4)} (h : Tri F) :
    q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  rcases T5 h with hz | hz | hz
  · exact tri_Z0 h hz
  · have := tri_Z0 (tri_perm h (Equiv.swap 0 1) (by decide)) (z_swap01 hz)
    rwa [cnt_pf, cnt_pf] at this
  · have := tri_Z0 (tri_perm h (Equiv.swap 0 2) (by decide)) (z_swap02 hz)
    rwa [cnt_pf, cnt_pf] at this

/-- **The conjectured bound in the triangle case.** -/
theorem tri_case (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F) (hR : ¬ Reducible F)
    (hT : Tight F) (k : Fin 4) (hk : ∀ s ∈ F, TwoFix s → s k = none)
    (hns : ∀ c, ∃ s ∈ F, TwoFix s ∧ s c = none) :
    q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  have := tri_final (tri_frame hq hP hR hT k hk hns)
  rwa [cnt_pf, cnt_pf] at this

end SubcubeFour.Main

#print axioms SubcubeFour.Main.tri_case

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure SubcubeFour.Bound

namespace SubcubeFour.Main

variable {q : ℕ}

/-! ## Frame of the star case (all 2-dimensional parts fix coordinate 0) -/

structure Star (F : Finset (Cube q 4)) : Prop where
  q2 : 2 ≤ q
  part : IsPartition F
  irr : ¬ Reducible F
  tight : Tight F
  st : ∀ s ∈ F, TwoFix s → s 0 ≠ none

def p03 (a b : Fin q) : Cube q 4 := ![some a, none, none, some b]

theorem pl03 (a b : Fin q) : (pl 0 3 a b : Cube q 4) = p03 a b := by
  funext m; fin_cases m <;> simp [pl, p03]

theorem pt4 (x0 x1 x2 x3 : Fin q) :
    (fun m => some ((![x0, x1, x2, x3] : Fin 4 → Fin q) m) : Cube q 4) =
      ![some x0, some x1, some x2, some x3] := by
  funext m; fin_cases m <;> rfl

noncomputable def SB (F : Finset (Cube q 4)) (a : Fin q) (j : Fin 4) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun b => pl 0 j a b ∈ F)

theorem mem_SB {F : Finset (Cube q 4)} {a b : Fin q} {j : Fin 4} :
    b ∈ SB F a j ↔ pl 0 j a b ∈ F := by simp [SB]

noncomputable def tt (F : Finset (Cube q 4)) (a : Fin q) : ℕ :=
  (SB F a 1).card + (SB F a 2).card + (SB F a 3).card

noncomputable def pp (F : Finset (Cube q 4)) (a : Fin q) : ℕ :=
  by classical exact ((ptS F).filter (fun x => x 0 = a)).card

noncomputable def cc (F : Finset (Cube q 4)) (a : Fin q) : ℤ :=
  (q : ℤ) * (q - 1) - q * tt F a + pp F a

theorem pp_sum (F : Finset (Cube q 4)) : ∑ a, pp F a ≤ cnt F 0 := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter (ptS F) Finset.univ (fun x => x 0)
  have h2 : ((ptS F).filter (fun x => x 0 ∈ (Finset.univ : Finset (Fin q)))).card ≤
      (ptS F).card := Finset.card_filter_le _ _
  calc ∑ a, pp F a = ∑ a, ((ptS F).filter (fun x => x 0 = a)).card := by
        unfold pp; congr 1
    _ ≤ (ptS F).card := h ▸ h2
    _ ≤ cnt F 0 := ptS_le F

/-- Reformulation of the sum: if Σ c_a ≥ q(q−1), the conjectured inequality holds. -/
theorem reduce_sum {F : Finset (Cube q 4)} (hq : 1 ≤ q)
    (h2 : cnt F 2 ≤ ∑ a, tt F a) (hsum : (q : ℤ) * (q - 1) ≤ ∑ a, cc F a) :
    q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  have hp := pp_sum F
  have e : ∑ a, cc F a = (q : ℤ) * ((q : ℤ) * (q - 1)) - q * ∑ a, (tt F a : ℤ) +
      ∑ a, (pp F a : ℤ) := by
    simp only [cc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2' : (cnt F 2 : ℤ) ≤ ∑ a, (tt F a : ℤ) := by exact_mod_cast h2
  have hp' : ∑ a, (pp F a : ℤ) ≤ cnt F 0 := by exact_mod_cast hp
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have key : (q : ℤ) * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2' hq0]
  have : ((q * cnt F 2 : ℕ) : ℤ) ≤ ((cnt F 0 + q * (q - 1) ^ 2 : ℕ) : ℤ) := by
    push_cast [hq]; exact key
  exact_mod_cast this

section
variable {F : Finset (Cube q 4)} (h : Star F)
include h

theorem sq0 : 0 < q := by have := h.q2; omega

theorem scl {s t : Cube q 4} (hs : s ∈ F) (ht : t ∈ F) (m : Fin 4)
    (hm : (s m = none ∧ t m ≠ none) ∨ (s m ≠ none ∧ t m = none))
    (hc : ∀ m, s m = none ∨ t m = none ∨ s m = t m) : False := by
  refine clash (sq0 h) h.part hs ht ?_ hc
  rintro rfl
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 h1
  · exact h1 h2

theorem sfib (c : Cube q 4) (i : Fin 4) (hci : c i = none) {t : Cube q 4} (ht : t ∈ F)
    (m : Fin 4) (hmi : m ≠ i) (htm : t m = none) (hcm : c m ≠ none)
    (hall : ∀ b, Function.update c i (some b) ∈ F) : False := by
  apply fiber_reducible h.q2 h.irr c i hci hall
  refine ⟨t, ht, fun b e => hcm ?_⟩
  have := congrFun e m
  rw [Function.update_of_ne hmi] at this
  rw [← this]; exact htm

theorem star_shape {s : Cube q 4} (hs : s ∈ F) {x0 x1 x2 x3 : Fin q}
    (hx : (![x0, x1, x2, x3] : Fin 4 → Fin q) ∈ s.pts) :
    s = ![some x0, some x1, some x2, some x3] ∨ s = ![none, some x1, some x2, some x3] ∨
    s = ![some x0, none, some x2, some x3] ∨ s = ![some x0, some x1, none, some x3] ∨
    s = ![some x0, some x1, some x2, none] ∨ s = ![some x0, some x1, none, none] ∨
    s = ![some x0, none, some x2, none] ∨ s = ![some x0, none, none, some x3] := by
  have hn := nstar_le_two h.q2 h.part h.irr h.tight hs
  rw [nstar_eq] at hn
  have hm := mem_pts.mp hx
  have e0 : s 0 = none ∨ s 0 = some x0 := hm 0
  have e1 : s 1 = none ∨ s 1 = some x1 := hm 1
  have e2 : s 2 = none ∨ s 2 = some x2 := hm 2
  have e3 : s 3 = none ∨ s 3 = some x3 := hm 3
  have hseq : s = ![s 0, s 1, s 2, s 3] := by funext m; fin_cases m <;> rfl
  rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
    rcases e3 with e3 | e3 <;> rw [e0, e1, e2, e3] at hn hseq <;> simp at hn <;> subst hseq
  all_goals first
    | (simp; done)
    | (exfalso; have := h.st _ hs (twofix_of_nstar (by rw [nstar_eq]; simp)); simp at this)

theorem star_forms {s : Cube q 4} (hs : s ∈ F) (hD : TwoFix s) :
    ∃ a b, s = p01 a b ∨ s = p02 a b ∨ s = p03 a b := by
  have h2 := nstar_of_twofix hD
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h.st s hs hD)
  rw [nstar_eq, ha] at h2
  rcases h1 : s 1 with _ | b <;> rcases h2' : s 2 with _ | c <;> rcases h3 : s 3 with _ | d
  all_goals (try (exfalso; rw [h1, h2', h3] at h2; simp at h2; done))
  · exact ⟨a, d, Or.inr (Or.inr (funext fun m => by fin_cases m <;> simp [p03, ha, h1, h2', h3]))⟩
  · exact ⟨a, c, Or.inr (Or.inl (funext fun m => by fin_cases m <;> simp [p02, ha, h1, h2', h3]))⟩
  · exact ⟨a, b, Or.inl (funext fun m => by fin_cases m <;> simp [p01, ha, h1, h2', h3])⟩

theorem cnt2_star : cnt F 2 ≤ ∑ a, tt F a := by
  classical
  have hsub : F.filter (fun s => nstar s = 2) ⊆ Finset.univ.biUnion (fun a =>
      ((SB F a 1).image (p01 a) ∪ (SB F a 2).image (p02 a)) ∪ (SB F a 3).image (p03 a)) := by
    intro s hs
    obtain ⟨hsF, hs2⟩ := Finset.mem_filter.mp hs
    obtain ⟨a, b, hab⟩ := star_forms h hsF (twofix_of_nstar hs2)
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rcases hab with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (mem_SB.2 (by rw [pl01]; exact hsF))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_SB.2 (by rw [pl02]; exact hsF))))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (mem_SB.2 (by rw [pl03]; exact hsF)))
  calc cnt F 2 = (F.filter (fun s => nstar s = 2)).card := rfl
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ a, tt F a := by
      apply Finset.sum_le_sum
      intro a _
      have e1 := Finset.card_union_le ((SB F a 1).image (p01 a) ∪ (SB F a 2).image (p02 a))
        ((SB F a 3).image (p03 a))
      have e2 := Finset.card_union_le ((SB F a 1).image (p01 a)) ((SB F a 2).image (p02 a))
      have e3 : ((SB F a 1).image (p01 a)).card ≤ (SB F a 1).card := Finset.card_image_le
      have e4 : ((SB F a 2).image (p02 a)).card ≤ (SB F a 2).card := Finset.card_image_le
      have e5 : ((SB F a 3).image (p03 a)).card ≤ (SB F a 3).card := Finset.card_image_le
      unfold tt
      omega

/-- U (the lines in direction 0) is nonempty. -/
theorem U_ne : ∃ y1 y2 y3, (![none, some y1, some y2, some y3] : Cube q 4) ∈ F := by
  obtain ⟨s, hs, hs0⟩ := exists_none h.q2 h.part h.irr h.tight 0 1 (by decide)
  have hx := pt_mem s ⟨0, sq0 h⟩
  have e : pt s ⟨0, sq0 h⟩ = ![pt s ⟨0, sq0 h⟩ 0, pt s ⟨0, sq0 h⟩ 1, pt s ⟨0, sq0 h⟩ 2,
      pt s ⟨0, sq0 h⟩ 3] := by funext m; fin_cases m <;> rfl
  rw [e] at hx
  obtain ⟨x0, x1, x2, x3, hx'⟩ : ∃ x0 x1 x2 x3 : Fin q,
      (![x0, x1, x2, x3] : Fin 4 → Fin q) ∈ s.pts := ⟨_, _, _, _, hx⟩
  clear e hx
  rcases star_shape h hs hx' with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 <;> subst e1 <;>
    simp at hs0
  exact ⟨_, _, _, hs⟩

end

/-! ### Invariance under permutations of coordinates fixing coordinate 0 -/

theorem pl_comp (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) (j : Fin 4) (a b : Fin q) :
    (pl 0 j a b : Cube q 4) ∘ σ.symm = pl 0 (σ j) a b := by
  funext m
  simp only [Function.comp, pl, Equiv.symm_apply_eq, h0]

theorem SB_pf (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) (F : Finset (Cube q 4)) (a : Fin q)
    (j : Fin 4) : SB (pf σ F) a j = SB F a (σ j) := by
  ext b
  rw [mem_SB, mem_SB, mem_pf, pl_comp σ h0]

theorem pp_pf (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) (F : Finset (Cube q 4)) (a : Fin q) :
    pp (pf σ F) a = pp F a := by
  classical
  have h0' : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact h0.symm
  unfold pp
  apply Finset.card_bij' (fun x _ => x ∘ σ.symm) (fun y _ => y ∘ σ)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_ptS.2 ?_, by simp [h0', hx2]⟩
    have := mem_pf.mp (mem_ptS.1 hx1)
    exact this
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨mem_ptS.2 (mem_pf.2 ?_), by simp [h0, hy2]⟩
    have := mem_ptS.1 hy1
    convert this using 1
    funext i; simp
  · intro x _; funext i; simp
  · intro y _; funext i; simp

theorem star_pf (σ : Equiv.Perm (Fin 4)) (h0 : σ 0 = 0) {F : Finset (Cube q 4)} (h : Star F) :
    Star (pf σ F) where
  q2 := h.q2
  part := part_pf _ h.part
  irr := irr_pf _ h.irr
  tight := tight_pf _ h.tight
  st := by
    intro s hs hD
    have h1 := h.st _ (mem_pf.mp hs) (twofix_comp _ hD)
    have h0' : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact h0.symm
    simpa [h0'] using h1

theorem cc_swap12 (F : Finset (Cube q 4)) (a : Fin q) :
    cc (pf (Equiv.swap 1 2) F) a = cc F a := by
  have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
  have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
  have e3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  unfold cc tt
  rw [SB_pf _ (by decide), SB_pf _ (by decide), SB_pf _ (by decide), pp_pf _ (by decide), e1, e2,
    e3]
  push_cast; ring

theorem cc_swap13 (F : Finset (Cube q 4)) (a : Fin q) :
    cc (pf (Equiv.swap 1 3) F) a = cc F a := by
  have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have e3 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  unfold cc tt
  rw [SB_pf _ (by decide), SB_pf _ (by decide), SB_pf _ (by decide), pp_pf _ (by decide), e1, e2,
    e3]
  push_cast; ring

theorem cc_swap23 (F : Finset (Cube q 4)) (a : Fin q) :
    cc (pf (Equiv.swap 2 3) F) a = cc F a := by
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have e2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
  have e3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  unfold cc tt
  rw [SB_pf _ (by decide), SB_pf _ (by decide), SB_pf _ (by decide), pp_pf _ (by decide), e1, e2,
    e3]
  push_cast; ring

end SubcubeFour.Main

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure SubcubeFour.Bound

namespace SubcubeFour.Arith

/-- Lemma K (α): if `|U| = q r − c0`, `r ≤ c0 ≤ q − 2` and `|U| ≤ r k`, then
`(q−1)(q−c0) ≤ q k − |U|`. -/
theorem lemK_alpha (q r k c0 U : ℤ) (hr : 1 ≤ r) (hrc : r ≤ c0) (hc : c0 + 2 ≤ q)
    (hU : U = q * r - c0) (hUk : U ≤ r * k) :
    (q - 1) * (q - c0) ≤ q * k - U := by
  subst hU
  have h1 : r * (k + c0 + 1 - q - r) ≥ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hrc)]
  have h2 : k + c0 + 1 - q - r ≥ 0 := by
    rcases lt_or_ge (k + c0 + 1 - q - r) 0 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr) (le_of_lt (neg_pos.mpr h))]
    · exact h
  have hq0 : 0 ≤ q := by linarith
  nlinarith [mul_nonneg hq0 h2]

/-- Lemma K (β2): if the number `u` of points of U in row ρ satisfies `u + c0 + 1 ≥ q + r`
(every other row misses at least one point), then `(q−1)(q−c0) ≤ 2q(r−1) + q u − |U|`. -/
theorem lemK_beta2 (q r c0 U u : ℤ) (hr : 1 ≤ r) (hq : 0 ≤ q)
    (hU : U = q * r - c0) (hu : q + r ≤ u + c0 + 1) :
    (q - 1) * (q - c0) ≤ 2 * q * (r - 1) + q * u - U := by
  subst hU
  have h3 : 0 ≤ u + c0 + 1 - q - r + 2 * (r - 1) := by linarith
  nlinarith [mul_nonneg hq h3]

/-- Lemma K (β1): if `w ≥ 1`, then `(q−1)(q−c0) ≤ 2q(k−1) + q w − |U|`. -/
theorem lemK_beta1 (q r k c0 U w : ℤ) (hr : 1 ≤ r) (hrc : r ≤ c0) (hc : c0 + 2 ≤ q)
    (hU : U = q * r - c0) (hUk : U ≤ r * k) (hw : 1 ≤ w) :
    (q - 1) * (q - c0) ≤ 2 * q * (k - 1) + q * w - U := by
  subst hU
  have h1 : r * (2 * k - r - q + c0) ≥ 0 := by
    rcases eq_or_lt_of_le hr with h | h
    · subst h; nlinarith
    · have hr2 : (2 : ℤ) ≤ r := by linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ r) (by linarith : (0 : ℤ) ≤ q - r),
        mul_nonneg (by linarith : (0 : ℤ) ≤ c0) (by linarith : (0 : ℤ) ≤ r - 2)]
  have h2 : 2 * k - r - q + c0 ≥ 0 := by
    rcases lt_or_ge (2 * k - r - q + c0) 0 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr) (le_of_lt (neg_pos.mpr h))]
    · exact h
  have hq0 : 0 ≤ q := by linarith
  nlinarith [mul_nonneg hq0 h2]

/-- Conclusion of Lemma K: `(q−1) c0 + (q−1)(q−c0) = q(q−1)`. -/
theorem lemK_sum (q c0 : ℤ) : (q - 1) * c0 + (q - 1) * (q - c0) = q * (q - 1) := by ring

end SubcubeFour.Arith

namespace SubcubeFour.Main

variable {q : ℕ}

/-! ## Lemma K (the core of the star case) -/

noncomputable def UU (F : Finset (Cube q 4)) (z0 : Fin q) : Finset (Fin q × Fin q) :=
  by classical exact (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => (![none, some p.1, some p.2, some z0] : Cube q 4) ∈ F)

theorem mem_UU {F : Finset (Cube q 4)} {z0 y1 y2 : Fin q} :
    (y1, y2) ∈ UU F z0 ↔ (![none, some y1, some y2, some z0] : Cube q 4) ∈ F := by
  simp [UU]

/-- Points of U in row e (the set of y1). -/
noncomputable def rowU (F : Finset (Cube q 4)) (z0 e : Fin q) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun y1 => (y1, e) ∈ UU F z0)
/-- Points of U in column γ (the set of y2). -/
noncomputable def colU (F : Finset (Cube q 4)) (z0 g : Fin q) : Finset (Fin q) :=
  by classical exact Finset.univ.filter (fun y2 => (g, y2) ∈ UU F z0)

theorem mem_rowU {F : Finset (Cube q 4)} {z0 e y1 : Fin q} :
    y1 ∈ rowU F z0 e ↔ (y1, e) ∈ UU F z0 := by simp [rowU]
theorem mem_colU {F : Finset (Cube q 4)} {z0 g y2 : Fin q} :
    y2 ∈ colU F z0 g ↔ (g, y2) ∈ UU F z0 := by simp [colU]

theorem card_rows (F : Finset (Cube q 4)) (z0 : Fin q) :
    (UU F z0).card = ∑ e ∈ (UU F z0).image Prod.snd, (rowU F z0 e).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (UU F z0).image Prod.snd)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_congr rfl
  intro e _
  refine Finset.card_bij' (fun p _ => p.1) (fun y1 _ => (y1, e)) (fun p hp => ?_)
    (fun y1 hy1 => ?_) (fun p hp => ?_) (fun y1 _ => rfl)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    rw [mem_rowU, ← hp2]; exact hp1
  · exact Finset.mem_filter.mpr ⟨mem_rowU.1 hy1, rfl⟩
  · obtain ⟨-, hp2⟩ := Finset.mem_filter.mp hp
    rw [← hp2]

theorem card_cols (F : Finset (Cube q 4)) (z0 : Fin q) :
    (UU F z0).card = ∑ g ∈ (UU F z0).image Prod.fst, (colU F z0 g).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (UU F z0).image Prod.fst)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_congr rfl
  intro g _
  refine Finset.card_bij' (fun p _ => p.2) (fun y2 _ => (g, y2)) (fun p hp => ?_)
    (fun y2 hy2 => ?_) (fun p hp => ?_) (fun y2 _ => rfl)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    rw [mem_colU, ← hp2]; exact hp1
  · exact Finset.mem_filter.mpr ⟨mem_colU.1 hy2, rfl⟩
  · obtain ⟨-, hp2⟩ := Finset.mem_filter.mp hp
    rw [← hp2]

/-- Lower bound on the number of points (by injectivity). -/
theorem pts_lb {F : Finset (Cube q 4)} {ι : Type*} (S : Finset ι) (f : ι → Fin 4 → Fin q)
    (hinj : Set.InjOn f S) (P : (Fin 4 → Fin q) → Prop) [DecidablePred P]
    (hmem : ∀ i ∈ S, (fun m => some (f i m) : Cube q 4) ∈ F) (hP : ∀ i ∈ S, P (f i)) :
    S.card ≤ ((ptS F).filter P).card :=
  Finset.card_le_card_of_injOn f
    (fun i hi => Finset.mem_filter.mpr ⟨mem_ptS.2 (hmem i hi), hP i hi⟩) hinj

theorem pts_sum (F : Finset (Cube q 4)) (x : Fin q) (m : Fin 4) (T : Finset (Fin q)) :
    ∑ e ∈ T, ((ptS F).filter (fun y => y 0 = x ∧ y m = e)).card ≤ pp F x := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter ((ptS F).filter (fun y => y 0 = x)) T
    (fun y => y m)
  calc ∑ e ∈ T, ((ptS F).filter (fun y => y 0 = x ∧ y m = e)).card
      = ∑ e ∈ T, (((ptS F).filter (fun y => y 0 = x)).filter (fun y => y m = e)).card := by
        apply Finset.sum_congr rfl; intro e _; rw [Finset.filter_filter]
    _ = _ := h
    _ ≤ ((ptS F).filter (fun y => y 0 = x)).card := Finset.card_filter_le _ _
    _ = pp F x := by unfold pp; congr 1

theorem card_not_row (F : Finset (Cube q 4)) (z0 e : Fin q) :
    (Finset.univ.filter (fun y1 => (y1, e) ∉ UU F z0)).card = q - (rowU F z0 e).card := by
  classical
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
    (fun y1 => (y1, e) ∈ UU F z0)
  rw [Finset.card_univ, Fintype.card_fin] at this
  have e2 : rowU F z0 e = Finset.univ.filter (fun y1 => (y1, e) ∈ UU F z0) := by
    ext y1; simp [mem_rowU]
  rw [e2]; omega

theorem card_not_col (F : Finset (Cube q 4)) (z0 g : Fin q) :
    (Finset.univ.filter (fun y2 => (g, y2) ∉ UU F z0)).card = q - (colU F z0 g).card := by
  classical
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
    (fun y2 => (g, y2) ∈ UU F z0)
  rw [Finset.card_univ, Fintype.card_fin] at this
  have e2 : colU F z0 g = Finset.univ.filter (fun y2 => (g, y2) ∈ UU F z0) := by
    ext y2; simp [mem_colU]
  rw [e2]; omega

section
variable {F : Finset (Cube q 4)} (h : Star F)
include h

theorem cc_ge_pp {a : Fin q} (htt : tt F a ≤ q - 1) : (pp F a : ℤ) ≤ cc F a := by
  unfold cc
  have hq1 : 1 ≤ q := by have := h.q2; omega
  have : (tt F a : ℤ) ≤ q - 1 := by
    have : ((tt F a : ℕ) : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast htt
    push_cast [hq1] at this; exact this
  nlinarith

set_option maxHeartbeats 2000000 in
/-- Main part of Lemma K (value z0 of coordinate 3 of the planes, slice a, rows as the
orientation). -/
theorem coreK {a z0 b0 : Fin q} (hB1 : ∀ b, p01 a b ∉ F) (hB2 : ∀ b, p02 a b ∉ F)
    (hb0 : b0 ≠ z0) (hb0F : p03 a b0 ∈ F)
    (hU3 : ∀ y1 y2 y3, (![none, some y1, some y2, some y3] : Cube q 4) ∈ F → y3 = z0)
    (hUne : (UU F z0).Nonempty)
    (hnocol : ∀ y1, (![some a, some y1, none, some z0] : Cube q 4) ∉ F)
    (htt : tt F a ≤ q - 1) (hc : cc F a ≤ q - 2) :
    ∃ b, (q : ℤ) * (q - 1) ≤ cc F b + (q - 1) * cc F a := by
  classical
  have hq := h.q2
  set RR := (UU F z0).image Prod.snd with hRR
  set KK := (UU F z0).image Prod.fst with hKK
  set N := (UU F z0).card with hN
  have hN1 : N = ∑ e ∈ RR, (rowU F z0 e).card := card_rows F z0
  have hN2 : N = ∑ g ∈ KK, (colU F z0 g).card := card_cols F z0
  -- rows and columns are not filled by U
  have row_nf : ∀ e, ∃ y1, (y1, e) ∉ UU F z0 := by
    intro e
    by_contra hcon
    push Not at hcon
    exact sfib h ![none, none, some e, some z0] 1 rfl hb0F 2 (by decide) (by simp [p03])
      (by simp) (fun b => by rw [upd_eq]; simpa using mem_UU.1 (hcon b))
  have col_nf : ∀ g, ∃ y2, (g, y2) ∉ UU F z0 := by
    intro g
    by_contra hcon
    push Not at hcon
    exact sfib h ![none, some g, none, some z0] 2 rfl hb0F 1 (by decide) (by simp [p03])
      (by simp) (fun b => by rw [upd_eq]; simpa using mem_UU.1 (hcon b))
  have hu_le : ∀ e, (rowU F z0 e).card ≤ q - 1 := by
    intro e
    obtain ⟨y1, hy1⟩ := row_nf e
    have : rowU F z0 e ⊆ Finset.univ.erase y1 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl; exact hy1 (mem_rowU.1 hx)
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hw_le : ∀ g, (colU F z0 g).card ≤ q - 1 := by
    intro g
    obtain ⟨y2, hy2⟩ := col_nf g
    have : colU F z0 g ⊆ Finset.univ.erase y2 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl; exact hy2 (mem_colU.1 hx)
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hu_pos : ∀ e ∈ RR, 1 ≤ (rowU F z0 e).card := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.card_pos.mpr ⟨p.1, mem_rowU.2 hp⟩
  have hw_pos : ∀ g ∈ KK, 1 ≤ (colU F z0 g).card := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.card_pos.mpr ⟨p.2, mem_colU.2 hp⟩
  have hu_k : ∀ e, (rowU F z0 e).card ≤ KK.card := by
    intro e
    apply Finset.card_le_card
    intro y1 hy1
    exact Finset.mem_image.mpr ⟨(y1, e), mem_rowU.1 hy1, rfl⟩
  have hr_pos : 1 ≤ RR.card := Finset.card_pos.mpr (hUne.image _)
  have hk_pos : 1 ≤ KK.card := Finset.card_pos.mpr (hUne.image _)
  have inR : ∀ {e}, e ∈ RR → ∃ u1, (![none, some u1, some e, some z0] : Cube q 4) ∈ F := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact ⟨p.1, mem_UU.1 hp⟩
  have inK : ∀ {g}, g ∈ KK → ∃ u2, (![none, some g, some u2, some z0] : Cube q 4) ∈ F := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨p.2, mem_UU.1 hp⟩
  -- points of slice a
  have covA : ∀ y1 e, e ∈ RR → (y1, e) ∉ UU F z0 →
      (![some a, some y1, some e, some z0] : Cube q 4) ∈ F := by
    intro y1 e he hy
    obtain ⟨u1, hu1⟩ := inR he
    obtain ⟨s, hs, hxs⟩ := h.part.2 ![a, y1, e, z0]
    rcases star_shape h hs hxs with e' | e' | e' | e' | e' | e' | e' | e' <;> subst e'
    · exact hs
    · exact absurd (mem_UU.2 hs) hy
    · exact (scl h hs hu1 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
    · exact absurd hs (hnocol y1)
    · exact (scl h hs hb0F 1 (by simp [p03]) (by intro m; fin_cases m <;> simp [p03])).elim
    · exact absurd hs (hB1 y1)
    · exact absurd hs (hB2 e)
    · exact (scl h hs hu1 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
  have PA : ∀ e ∈ RR, ((q : ℤ) - (rowU F z0 e).card) ≤
      (((ptS F).filter (fun y => y 0 = a ∧ y 2 = e)).card : ℤ) := by
    intro e he
    have := pts_lb (F := F) (Finset.univ.filter (fun y1 => (y1, e) ∉ UU F z0))
      (fun y1 => ![a, y1, e, z0])
      (fun y1 _ y1' _ e' => by have := congrFun e' 1; simpa using this)
      (fun y => y 0 = a ∧ y 2 = e)
      (fun y1 hy1 => by rw [pt4]; exact covA y1 e he (Finset.mem_filter.mp hy1).2)
      (fun y1 _ => by simp)
    rw [card_not_row] at this
    have h1 := hu_le e
    omega
  have hpa : ∑ e ∈ RR, ((q : ℤ) - (rowU F z0 e).card) ≤ pp F a := by
    have h1 := Finset.sum_le_sum PA
    have h2 : (∑ e ∈ RR, ((ptS F).filter (fun y => y 0 = a ∧ y 2 = e)).card : ℕ) ≤ pp F a :=
      pts_sum F a 2 RR
    have h3 : ((∑ e ∈ RR, ((ptS F).filter (fun y => y 0 = a ∧ y 2 = e)).card : ℕ) : ℤ) ≤
        pp F a := by exact_mod_cast h2
    push_cast at h3
    linarith
  set c0 : ℤ := ∑ e ∈ RR, ((q : ℤ) - (rowU F z0 e).card) with hc0def
  have hc0N : c0 = q * RR.card - N := by
    rw [hc0def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hN1]
    push_cast; ring
  have hcA : (pp F a : ℤ) ≤ cc F a := cc_ge_pp h htt
  have hc0le : c0 ≤ q - 2 := by linarith
  have hrc : (RR.card : ℤ) ≤ c0 := by
    rw [hc0def]
    have : ∑ e ∈ RR, (1 : ℤ) ≤ ∑ e ∈ RR, ((q : ℤ) - (rowU F z0 e).card) := by
      apply Finset.sum_le_sum; intro e _
      have := hu_le e
      have : ((rowU F z0 e).card : ℤ) ≤ q - 1 := by
        have : (((rowU F z0 e).card : ℕ) : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast this
        push_cast [show 1 ≤ q by omega] at this; exact this
      linarith
    simpa using this
  have hNrk : (N : ℤ) ≤ RR.card * KK.card := by
    have : N ≤ RR.card * KK.card := by
      rw [hN1]
      calc ∑ e ∈ RR, (rowU F z0 e).card ≤ ∑ e ∈ RR, KK.card := Finset.sum_le_sum (fun e _ => hu_k e)
        _ = RR.card * KK.card := by simp
    exact_mod_cast this
  -- a point v, and a slice b in which v is not a point
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ ∈ RR := hUne.image Prod.snd
  obtain ⟨v1, hv1⟩ := row_nf ρ
  obtain ⟨u1ρ, hu1ρ⟩ := inR hρ
  obtain ⟨b, hb⟩ : ∃ b, (![some b, some v1, some ρ, some z0] : Cube q 4) ∉ F := by
    by_contra hcon
    push Not at hcon
    exact sfib h ![none, some v1, some ρ, some z0] 0 rfl hb0F 1 (by decide) (by simp [p03])
      (by simp) (fun b => by rw [upd_eq]; simpa using hcon b)
  have hv : (![some b, some v1, none, some z0] : Cube q 4) ∈ F ∨
      (![some b, some v1, some ρ, none] : Cube q 4) ∈ F ∨ p01 b v1 ∈ F := by
    obtain ⟨s, hs, hxs⟩ := h.part.2 ![b, v1, ρ, z0]
    rcases star_shape h hs hxs with e' | e' | e' | e' | e' | e' | e' | e' <;> subst e'
    · exact absurd hs hb
    · exact absurd (mem_UU.2 hs) hv1
    · exact (scl h hs hu1ρ 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hs)
    · exact (scl h hs hu1ρ 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
    · exact (scl h hs hu1ρ 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
  refine ⟨b, ?_⟩
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hcA0 : (0 : ℤ) ≤ cc F a := le_trans (by positivity) hcA
  -- numerical conclusion: done if c_b ≥ (q−1)(q−c0)
  have finish : (q - 1 : ℤ) * (q - c0) ≤ cc F b → (q : ℤ) * (q - 1) ≤ cc F b + (q - 1) * cc F a := by
    intro hK
    have : (q - 1 : ℤ) * c0 ≤ (q - 1) * cc F a :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  apply finish
  by_cases ht0 : tt F b = 0
  · have : cc F b = q * (q - 1) + pp F b := by unfold cc; rw [ht0]; push_cast; ring
    rw [this]
    have : (0 : ℤ) ≤ pp F b := by positivity
    nlinarith
  have hne : (∃ e, p01 b e ∈ F) ∨ (∃ e, p02 b e ∈ F) ∨ (∃ e, p03 b e ∈ F) := by
    by_contra hcon
    simp only [not_or, not_exists] at hcon
    apply ht0
    unfold tt
    have e1 : SB F b 1 = ∅ := Finset.eq_empty_of_forall_notMem
      (fun e he => hcon.1 e (by rw [← pl01]; exact mem_SB.1 he))
    have e2 : SB F b 2 = ∅ := Finset.eq_empty_of_forall_notMem
      (fun e he => hcon.2.1 e (by rw [← pl02]; exact mem_SB.1 he))
    have e3 : SB F b 3 = ∅ := Finset.eq_empty_of_forall_notMem
      (fun e he => hcon.2.2 e (by rw [← pl03]; exact mem_SB.1 he))
    rw [e1, e2, e3]; rfl
  have SBe : ∀ j : Fin 4, (∀ e, pl 0 j b e ∉ F) → (SB F b j).card = 0 := by
    intro j hj
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem (fun e he => hj e (mem_SB.1 he))
  rcases hne with ⟨e1, he1⟩ | ⟨e2, he2⟩ | ⟨e3, he3⟩
  · -- case j_b = 1
    have hB2b : ∀ e, p02 b e ∉ F := fun e he =>
      scl h he1 he 1 (by simp [p01, p02]) (by intro m; fin_cases m <;> simp [p01, p02])
    have hB3b : ∀ e, p03 b e ∉ F := fun e he =>
      scl h he1 he 1 (by simp [p01, p03]) (by intro m; fin_cases m <;> simp [p01, p03])
    have httb : (tt F b : ℤ) ≤ q - KK.card := by
      have h2 := SBe 2 (fun e he => hB2b e (by rw [← pl02]; exact he))
      have h3 := SBe 3 (fun e he => hB3b e (by rw [← pl03]; exact he))
      have hd : ∀ g, g ∈ SB F b 1 → g ∈ KK → False := by
        intro g hg hgK
        obtain ⟨u2, hu2⟩ := inK hgK
        have hg' : p01 b g ∈ F := by rw [← pl01]; exact mem_SB.1 hg
        exact scl h hg' hu2 0 (by simp [p01]) (by intro m; fin_cases m <;> simp [p01])
      have := card_two hd
      unfold tt; rw [h2, h3]
      have : ((SB F b 1).card : ℤ) + KK.card ≤ q := by exact_mod_cast this
      push_cast; linarith
    have hccb : (q : ℤ) * (KK.card - 1) + pp F b ≤ cc F b := by
      unfold cc; nlinarith
    -- points of column γ
    have PA1 : ∀ g y2', (![some b, some g, some y2', none] : Cube q 4) ∈ F →
        ((q : ℤ) - 1) * (colU F z0 g).card ≤
          (((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℤ) := by
      intro g y2' hL
      have hcov : ∀ u2 y3, (g, u2) ∈ UU F z0 → y3 ≠ z0 →
          (![some b, some g, some u2, some y3] : Cube q 4) ∈ F := by
        intro u2 y3 hu hy3
        have hU := mem_UU.1 hu
        obtain ⟨s, hs, hxs⟩ := h.part.2 ![b, g, u2, y3]
        rcases star_shape h hs hxs with e' | e' | e' | e' | e' | e' | e' | e' <;> subst e'
        · exact hs
        · exact absurd (hU3 _ _ _ hs) hy3
        · exact (scl h hs he1 1 (by simp [p01]) (by intro m; fin_cases m <;> simp [p01])).elim
        · exact (scl h hs hL 2 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact (scl h hs hU 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact (scl h hs hU 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact absurd hs (hB2b u2)
        · exact absurd hs (hB3b y3)
      have := pts_lb (F := F) (colU F z0 g ×ˢ Finset.univ.erase z0)
        (fun p => ![b, g, p.1, p.2])
        (fun p _ p' _ e' => by
          have h1 := congrFun e' 2; have h2 := congrFun e' 3
          simp at h1 h2; exact Prod.ext h1 h2)
        (fun y => y 0 = b ∧ y 1 = g)
        (fun p hp => by
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          rw [pt4]; exact hcov p.1 p.2 (mem_colU.1 hp1) (Finset.ne_of_mem_erase hp2))
        (fun p _ => by simp)
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at this
      have : (((colU F z0 g).card * (q - 1) : ℕ) : ℤ) ≤ (((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℤ) := by exact_mod_cast this
      push_cast [show 1 ≤ q by omega] at this
      linarith
    have PB1 : ∀ g ∈ KK, ((q : ℤ) - (colU F z0 g).card) ≤
        (((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℤ) := by
      intro g hg
      by_cases hL : ∃ y2', (![some b, some g, some y2', none] : Cube q 4) ∈ F
      · obtain ⟨y2', hL⟩ := hL
        have h1 := PA1 g y2' hL
        have h2 := hw_pos g hg
        have : (1 : ℤ) ≤ (colU F z0 g).card := by exact_mod_cast h2
        nlinarith
      · push Not at hL
        obtain ⟨u2, hu2⟩ := inK hg
        have hcov : ∀ y2, (g, y2) ∉ UU F z0 →
            (![some b, some g, some y2, some z0] : Cube q 4) ∈ F := by
          intro y2 hy
          obtain ⟨s, hs, hxs⟩ := h.part.2 ![b, g, y2, z0]
          rcases star_shape h hs hxs with e' | e' | e' | e' | e' | e' | e' | e' <;> subst e'
          · exact hs
          · exact absurd (mem_UU.2 hs) hy
          · exact (scl h hs he1 1 (by simp [p01]) (by intro m; fin_cases m <;> simp [p01])).elim
          · exact (scl h hs hu2 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
          · exact absurd hs (hL y2)
          · exact (scl h hs hu2 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
          · exact absurd hs (hB2b y2)
          · exact absurd hs (hB3b z0)
        have := pts_lb (F := F) (Finset.univ.filter (fun y2 => (g, y2) ∉ UU F z0))
          (fun y2 => ![b, g, y2, z0])
          (fun y2 _ y2' _ e' => by have := congrFun e' 2; simpa using this)
          (fun y => y 0 = b ∧ y 1 = g)
          (fun y2 hy2 => by rw [pt4]; exact hcov y2 (Finset.mem_filter.mp hy2).2)
          (fun y2 _ => by simp)
        rw [card_not_col] at this
        have h1 := hw_le g
        omega
    have hsumb : ∑ g ∈ KK, (((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℤ) ≤
        pp F b := by
      have h2 := pts_sum F b 1 KK
      have h3 : ((∑ g ∈ KK, ((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℕ) : ℤ) ≤
          pp F b := by exact_mod_cast h2
      push_cast at h3; exact h3
    have hN2' : (N : ℤ) = ∑ g ∈ KK, ((colU F z0 g).card : ℤ) := by
      rw [hN2]; push_cast; rfl
    by_cases hv1K : v1 ∈ KK
    · -- the column of v meets U: the line in direction 3 through v
      have hL3 : (![some b, some v1, some ρ, none] : Cube q 4) ∈ F := by
        obtain ⟨u2, hu2⟩ := inK hv1K
        rcases hv with hv | hv | hv
        · exact (scl h hv hu2 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact hv
        · exact (scl h hv hu2 0 (by simp [p01]) (by intro m; fin_cases m <;> simp [p01])).elim
      have hP1 := PA1 v1 ρ hL3
      have hrest := Finset.sum_le_sum (fun g hg => PB1 g (Finset.mem_of_mem_erase hg)) (s := KK.erase v1)
      have s1 := Finset.add_sum_erase KK
        (fun g => (((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℤ)) hv1K
      have s2 := Finset.add_sum_erase KK (fun g => ((colU F z0 g).card : ℤ)) hv1K
      have s3 : ∑ g ∈ KK.erase v1, ((q : ℤ) - (colU F z0 g).card) =
          q * (KK.card - 1) - ∑ g ∈ KK.erase v1, ((colU F z0 g).card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hv1K]
        push_cast [show 1 ≤ KK.card from hk_pos]; ring
      have hw1 : (1 : ℤ) ≤ (colU F z0 v1).card := by exact_mod_cast hw_pos v1 hv1K
      have hK := SubcubeFour.Arith.lemK_beta1 q RR.card KK.card c0 N (colU F z0 v1).card
        (by exact_mod_cast hr_pos) hrc (by linarith) (by linarith) hNrk hw1
      try simp only at s1 s2
      nlinarith
    · have hall := Finset.sum_le_sum PB1
      have s3 : ∑ g ∈ KK, ((q : ℤ) - (colU F z0 g).card) =
          q * KK.card - ∑ g ∈ KK, ((colU F z0 g).card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      have hK := SubcubeFour.Arith.lemK_alpha q RR.card KK.card c0 N
        (by exact_mod_cast hr_pos) hrc (by linarith) (by linarith) hNrk
      have hk1 : (1 : ℤ) ≤ KK.card := by exact_mod_cast hk_pos
      nlinarith
  · -- case j_b = 2
    have hB1b : ∀ e, p01 b e ∉ F := fun e he =>
      scl h he he2 1 (by simp [p01, p02]) (by intro m; fin_cases m <;> simp [p01, p02])
    have hB3b : ∀ e, p03 b e ∉ F := fun e he =>
      scl h he2 he 2 (by simp [p02, p03]) (by intro m; fin_cases m <;> simp [p02, p03])
    have httb : (tt F b : ℤ) ≤ q - RR.card := by
      have h1 := SBe 1 (fun e he => hB1b e (by rw [← pl01]; exact he))
      have h3 := SBe 3 (fun e he => hB3b e (by rw [← pl03]; exact he))
      have hd : ∀ e, e ∈ SB F b 2 → e ∈ RR → False := by
        intro e he heR
        obtain ⟨u1, hu1⟩ := inR heR
        have he' : p02 b e ∈ F := by rw [← pl02]; exact mem_SB.1 he
        exact scl h he' hu1 0 (by simp [p02]) (by intro m; fin_cases m <;> simp [p02])
      have := card_two hd
      unfold tt; rw [h1, h3]
      have : ((SB F b 2).card : ℤ) + RR.card ≤ q := by exact_mod_cast this
      push_cast; linarith
    have hccb : (q : ℤ) * (RR.card - 1) + pp F b ≤ cc F b := by
      unfold cc; nlinarith
    have PA2 : ∀ e y1', (![some b, some y1', some e, none] : Cube q 4) ∈ F →
        ((q : ℤ) - 1) * (rowU F z0 e).card ≤
          (((ptS F).filter (fun y => y 0 = b ∧ y 2 = e)).card : ℤ) := by
      intro e y1' hL
      have hcov : ∀ u1 y3, (u1, e) ∈ UU F z0 → y3 ≠ z0 →
          (![some b, some u1, some e, some y3] : Cube q 4) ∈ F := by
        intro u1 y3 hu hy3
        have hU := mem_UU.1 hu
        obtain ⟨s, hs, hxs⟩ := h.part.2 ![b, u1, e, y3]
        rcases star_shape h hs hxs with e' | e' | e' | e' | e' | e' | e' | e' <;> subst e'
        · exact hs
        · exact absurd (hU3 _ _ _ hs) hy3
        · exact (scl h hs hL 1 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact (scl h hs he2 1 (by simp [p02]) (by intro m; fin_cases m <;> simp [p02])).elim
        · exact (scl h hs hU 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact absurd hs (hB1b u1)
        · exact (scl h hs hU 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact absurd hs (hB3b y3)
      have := pts_lb (F := F) (rowU F z0 e ×ˢ Finset.univ.erase z0)
        (fun p => ![b, p.1, e, p.2])
        (fun p _ p' _ e' => by
          have h1 := congrFun e' 1; have h2 := congrFun e' 3
          simp at h1 h2; exact Prod.ext h1 h2)
        (fun y => y 0 = b ∧ y 2 = e)
        (fun p hp => by
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          rw [pt4]; exact hcov p.1 p.2 (mem_rowU.1 hp1) (Finset.ne_of_mem_erase hp2))
        (fun p _ => by simp)
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at this
      have : (((rowU F z0 e).card * (q - 1) : ℕ) : ℤ) ≤ (((ptS F).filter (fun y => y 0 = b ∧ y 2 = e)).card : ℤ) := by exact_mod_cast this
      push_cast [show 1 ≤ q by omega] at this
      linarith
    have PB2 : ∀ e ∈ RR, ((q : ℤ) - (rowU F z0 e).card) ≤
        (((ptS F).filter (fun y => y 0 = b ∧ y 2 = e)).card : ℤ) := by
      intro e he
      by_cases hL : ∃ y1', (![some b, some y1', some e, none] : Cube q 4) ∈ F
      · obtain ⟨y1', hL⟩ := hL
        have h1 := PA2 e y1' hL
        have h2 := hu_pos e he
        have : (1 : ℤ) ≤ (rowU F z0 e).card := by exact_mod_cast h2
        nlinarith
      · push Not at hL
        obtain ⟨u1, hu1⟩ := inR he
        have hcov : ∀ y1, (y1, e) ∉ UU F z0 →
            (![some b, some y1, some e, some z0] : Cube q 4) ∈ F := by
          intro y1 hy
          obtain ⟨s, hs, hxs⟩ := h.part.2 ![b, y1, e, z0]
          rcases star_shape h hs hxs with e' | e' | e' | e' | e' | e' | e' | e' <;> subst e'
          · exact hs
          · exact absurd (mem_UU.2 hs) hy
          · exact (scl h hs hu1 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
          · exact (scl h hs he2 1 (by simp [p02]) (by intro m; fin_cases m <;> simp [p02])).elim
          · exact absurd hs (hL y1)
          · exact absurd hs (hB1b y1)
          · exact (scl h hs hu1 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
          · exact absurd hs (hB3b z0)
        have := pts_lb (F := F) (Finset.univ.filter (fun y1 => (y1, e) ∉ UU F z0))
          (fun y1 => ![b, y1, e, z0])
          (fun y1 _ y1' _ e' => by have := congrFun e' 1; simpa using this)
          (fun y => y 0 = b ∧ y 2 = e)
          (fun y1 hy1 => by rw [pt4]; exact hcov y1 (Finset.mem_filter.mp hy1).2)
          (fun y1 _ => by simp)
        rw [card_not_row] at this
        have h1 := hu_le e
        omega
    have hsumb : ∑ e ∈ RR, (((ptS F).filter (fun y => y 0 = b ∧ y 2 = e)).card : ℤ) ≤
        pp F b := by
      have h2 := pts_sum F b 2 RR
      have h3 : ((∑ e ∈ RR, ((ptS F).filter (fun y => y 0 = b ∧ y 2 = e)).card : ℕ) : ℤ) ≤
          pp F b := by exact_mod_cast h2
      push_cast at h3; exact h3
    have hL3 : (![some b, some v1, some ρ, none] : Cube q 4) ∈ F := by
      rcases hv with hv | hv | hv
      · exact (scl h hv he2 1 (by simp [p02]) (by intro m; fin_cases m <;> simp [p02])).elim
      · exact hv
      · exact absurd hv (hB1b v1)
    have hP2 := PA2 ρ v1 hL3
    have hrest := Finset.sum_le_sum (fun e he => PB2 e (Finset.mem_of_mem_erase he)) (s := RR.erase ρ)
    have s1 := Finset.add_sum_erase RR
      (fun e => (((ptS F).filter (fun y => y 0 = b ∧ y 2 = e)).card : ℤ)) hρ
    have s2 := Finset.add_sum_erase RR (fun e => ((q : ℤ) - (rowU F z0 e).card)) hρ
    have hrest1 : ((RR.erase ρ).card : ℤ) ≤ ∑ e ∈ RR.erase ρ, ((q : ℤ) - (rowU F z0 e).card) := by
      have : ∑ e ∈ RR.erase ρ, (1 : ℤ) ≤ ∑ e ∈ RR.erase ρ, ((q : ℤ) - (rowU F z0 e).card) := by
        apply Finset.sum_le_sum; intro e _
        have := hu_le e
        have : ((rowU F z0 e).card : ℤ) ≤ q - 1 := by
          have : (((rowU F z0 e).card : ℕ) : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast this
          push_cast [show 1 ≤ q by omega] at this; exact this
        linarith
      simpa using this
    have hce : ((RR.erase ρ).card : ℤ) = RR.card - 1 := by
      have := hr_pos; rw [Finset.card_erase_of_mem hρ]; omega
    try simp only at s1 s2
    have hu : q + (RR.card : ℤ) ≤ (rowU F z0 ρ).card + c0 + 1 := by linarith
    have hK := SubcubeFour.Arith.lemK_beta2 q RR.card c0 N (rowU F z0 ρ).card
      (by exact_mod_cast hr_pos) (by positivity) (by linarith) hu
    nlinarith
  · -- case j_b = 3
    have hB1b : ∀ e, p01 b e ∉ F := fun e he =>
      scl h he he3 1 (by simp [p01, p03]) (by intro m; fin_cases m <;> simp [p01, p03])
    have hB2b : ∀ e, p02 b e ∉ F := fun e he =>
      scl h he he3 2 (by simp [p02, p03]) (by intro m; fin_cases m <;> simp [p02, p03])
    have httb : (tt F b : ℤ) ≤ q - 1 := by
      have h1 := SBe 1 (fun e he => hB1b e (by rw [← pl01]; exact he))
      have h2 := SBe 2 (fun e he => hB2b e (by rw [← pl02]; exact he))
      have hd : ∀ e, e ∈ SB F b 3 → e ∈ ({z0} : Finset (Fin q)) → False := by
        intro e he hez
        rw [Finset.mem_singleton] at hez; subst hez
        have he' : p03 b e ∈ F := by rw [← pl03]; exact mem_SB.1 he
        exact scl h he' hu1ρ 0 (by simp [p03]) (by intro m; fin_cases m <;> simp [p03])
      have := card_two hd
      rw [Finset.card_singleton] at this
      unfold tt; rw [h1, h2]
      have : ((SB F b 3).card : ℤ) + 1 ≤ q := by exact_mod_cast this
      push_cast; linarith
    have hccb : (pp F b : ℤ) ≤ cc F b := by unfold cc; nlinarith
    have hcol : (![some b, some v1, none, some z0] : Cube q 4) ∈ F := by
      rcases hv with hv | hv | hv
      · exact hv
      · exact (scl h hv he3 1 (by simp [p03]) (by intro m; fin_cases m <;> simp [p03])).elim
      · exact absurd hv (hB1b v1)
    have PC : ∀ g ∈ KK, ((q : ℤ) - (colU F z0 g).card) ≤
        (((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℤ) := by
      intro g hg
      obtain ⟨u2, hu2⟩ := inK hg
      have hcov : ∀ y2, (g, y2) ∉ UU F z0 →
          (![some b, some g, some y2, some z0] : Cube q 4) ∈ F := by
        intro y2 hy
        obtain ⟨s, hs, hxs⟩ := h.part.2 ![b, g, y2, z0]
        rcases star_shape h hs hxs with e' | e' | e' | e' | e' | e' | e' | e' <;> subst e'
        · exact hs
        · exact absurd (mem_UU.2 hs) hy
        · exact (scl h hs hcol 1 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact (scl h hs hu2 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
        · exact (scl h hs he3 1 (by simp [p03]) (by intro m; fin_cases m <;> simp [p03])).elim
        · exact absurd hs (hB1b g)
        · exact absurd hs (hB2b y2)
        · exact (scl h hs hu2 0 (by simp) (by intro m; fin_cases m <;> simp)).elim
      have := pts_lb (F := F) (Finset.univ.filter (fun y2 => (g, y2) ∉ UU F z0))
        (fun y2 => ![b, g, y2, z0])
        (fun y2 _ y2' _ e' => by have := congrFun e' 2; simpa using this)
        (fun y => y 0 = b ∧ y 1 = g)
        (fun y2 hy2 => by rw [pt4]; exact hcov y2 (Finset.mem_filter.mp hy2).2)
        (fun y2 _ => by simp)
      rw [card_not_col] at this
      have h1 := hw_le g
      omega
    have hsumb : ∑ g ∈ KK, (((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℤ) ≤
        pp F b := by
      have h2 := pts_sum F b 1 KK
      have h3 : ((∑ g ∈ KK, ((ptS F).filter (fun y => y 0 = b ∧ y 1 = g)).card : ℕ) : ℤ) ≤
          pp F b := by exact_mod_cast h2
      push_cast at h3; exact h3
    have hN2' : (N : ℤ) = ∑ g ∈ KK, ((colU F z0 g).card : ℤ) := by
      rw [hN2]; push_cast; rfl
    have hall := Finset.sum_le_sum PC
    have s3 : ∑ g ∈ KK, ((q : ℤ) - (colU F z0 g).card) =
        q * KK.card - ∑ g ∈ KK, ((colU F z0 g).card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hK := SubcubeFour.Arith.lemK_alpha q RR.card KK.card c0 N
      (by exact_mod_cast hr_pos) hrc (by linarith) (by linarith) hNrk
    nlinarith

end

end SubcubeFour.Main

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure SubcubeFour.Bound

namespace SubcubeFour.Main

variable {q : ℕ}

theorem comp_swap12 (v0 v1 v2 v3 : Option (Fin q)) :
    (![v0, v1, v2, v3] : Cube q 4) ∘ (Equiv.swap (1 : Fin 4) 2).symm = ![v0, v2, v1, v3] := by
  funext m; fin_cases m <;> simp [Equiv.swap_apply_def]

theorem mem_pf12 {F : Finset (Cube q 4)} {v0 v1 v2 v3 : Option (Fin q)} :
    (![v0, v1, v2, v3] : Cube q 4) ∈ pf (Equiv.swap 1 2) F ↔ (![v0, v2, v1, v3] : Cube q 4) ∈ F := by
  rw [mem_pf, comp_swap12]

theorem tt_swap12 (F : Finset (Cube q 4)) (a : Fin q) :
    tt (pf (Equiv.swap 1 2) F) a = tt F a := by
  have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
  have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
  have e3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  unfold tt
  rw [SB_pf _ (by decide), SB_pf _ (by decide), SB_pf _ (by decide), e1, e2, e3]
  omega

section
variable {F : Finset (Cube q 4)} (h : Star F)
include h

/-- Lemma K when all 2-dimensional parts of slice a fix coordinate 3. -/
theorem coreK3 {a : Fin q} (hc : cc F a ≤ q - 2) (hne3 : (SB F a 3).Nonempty) :
    ∃ b, (q : ℤ) * (q - 1) ≤ cc F b + (q - 1) * cc F a := by
  classical
  have hq := h.q2
  obtain ⟨e3, he3⟩ := hne3
  have he3' : p03 a e3 ∈ F := by rw [← pl03]; exact mem_SB.1 he3
  have hB1 : ∀ b, p01 a b ∉ F := fun b hb =>
    scl h hb he3' 1 (by simp [p01, p03]) (by intro m; fin_cases m <;> simp [p01, p03])
  have hB2 : ∀ b, p02 a b ∉ F := fun b hb =>
    scl h hb he3' 2 (by simp [p02, p03]) (by intro m; fin_cases m <;> simp [p02, p03])
  have hS1 : (SB F a 1).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem (fun e he => hB1 e (by rw [← pl01]; exact mem_SB.1 he))
  have hS2 : (SB F a 2).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem (fun e he => hB2 e (by rw [← pl02]; exact mem_SB.1 he))
  have htt3 : tt F a = (SB F a 3).card := by unfold tt; rw [hS1, hS2]; ring
  obtain ⟨y1, y2, z0, hU⟩ := U_ne h
  have hnot : ∀ {y1' y2' y3'}, (![none, some y1', some y2', some y3'] : Cube q 4) ∈ F →
      y3' ∉ SB F a 3 := by
    intro y1' y2' y3' hU' hin
    have : p03 a y3' ∈ F := by rw [← pl03]; exact mem_SB.1 hin
    exact scl h this hU' 0 (by simp [p03]) (by intro m; fin_cases m <;> simp [p03])
  -- tt ≥ q − 1
  have hpp : (0 : ℤ) ≤ pp F a := by positivity
  have htt_ge : q - 1 ≤ tt F a := by
    by_contra hlt
    push Not at hlt
    have : (tt F a : ℤ) ≤ q - 2 := by omega
    unfold cc at hc
    nlinarith
  have hsub : SB F a 3 ⊆ Finset.univ.erase z0 := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl; exact hnot hU hx
  have htt : tt F a ≤ q - 1 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  have hU3 : ∀ y1' y2' y3', (![none, some y1', some y2', some y3'] : Cube q 4) ∈ F → y3' = z0 := by
    intro y1' y2' y3' hU'
    by_contra hne
    have hsub2 : SB F a 3 ⊆ (Finset.univ.erase z0).erase y3' := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
      rintro rfl; exact hnot hU' hx
    have := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  have hb0 : e3 ≠ z0 := by rintro rfl; exact hnot hU he3
  have hUne : (UU F z0).Nonempty := ⟨(y1, y2), mem_UU.2 hU⟩
  by_cases hnocol : ∀ y1', (![some a, some y1', none, some z0] : Cube q 4) ∉ F
  · exact coreK h hB1 hB2 hb0 he3' hU3 hUne hnocol htt hc
  · push Not at hnocol
    obtain ⟨c1, hc1⟩ := hnocol
    have hnorow : ∀ y2', (![some a, none, some y2', some z0] : Cube q 4) ∉ F := fun y2' hr =>
      scl h hc1 hr 1 (by simp) (by intro m; fin_cases m <;> simp)
    have h' := star_pf (Equiv.swap 1 2) (by decide) h
    have hB1' : ∀ b, p01 a b ∉ pf (Equiv.swap 1 2) F := by
      intro b hb; unfold p01 at hb; rw [mem_pf12] at hb; exact hB2 b hb
    have hB2' : ∀ b, p02 a b ∉ pf (Equiv.swap 1 2) F := by
      intro b hb; unfold p02 at hb; rw [mem_pf12] at hb; exact hB1 b hb
    have he3'' : p03 a e3 ∈ pf (Equiv.swap 1 2) F := by
      unfold p03; rw [mem_pf12]; exact he3'
    have hU3' : ∀ y1' y2' y3', (![none, some y1', some y2', some y3'] : Cube q 4) ∈
        pf (Equiv.swap 1 2) F → y3' = z0 := by
      intro y1' y2' y3' hx; rw [mem_pf12] at hx; exact hU3 _ _ _ hx
    have hUne' : (UU (pf (Equiv.swap 1 2) F) z0).Nonempty :=
      ⟨(y2, y1), mem_UU.2 (by rw [mem_pf12]; exact hU)⟩
    have hnocol' : ∀ y1', (![some a, some y1', none, some z0] : Cube q 4) ∉
        pf (Equiv.swap 1 2) F := by
      intro y1' hx; rw [mem_pf12] at hx; exact hnorow y1' hx
    have htt' : tt (pf (Equiv.swap 1 2) F) a ≤ q - 1 := by rw [tt_swap12]; exact htt
    have hc' : cc (pf (Equiv.swap 1 2) F) a ≤ q - 2 := by rw [cc_swap12]; exact hc
    obtain ⟨b, hb⟩ := coreK h' hB1' hB2' hb0 he3'' hU3' hUne' hnocol' htt' hc'
    exact ⟨b, by rwa [cc_swap12, cc_swap12] at hb⟩

/-- Lemma K (general slice). -/
theorem coreK_any {a : Fin q} (hc : cc F a ≤ q - 2) :
    ∃ b, (q : ℤ) * (q - 1) ≤ cc F b + (q - 1) * cc F a := by
  classical
  have hpp : (0 : ℤ) ≤ pp F a := by positivity
  have htt_pos : tt F a ≠ 0 := by
    intro h0
    unfold cc at hc
    rw [h0] at hc
    have hq := h.q2
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    push_cast at hc
    nlinarith
  by_cases h3 : (SB F a 3).Nonempty
  · exact coreK3 h hc h3
  by_cases h1 : (SB F a 1).Nonempty
  · have h' := star_pf (Equiv.swap 1 3) (by decide) h
    have hc' : cc (pf (Equiv.swap 1 3) F) a ≤ q - 2 := by rw [cc_swap13]; exact hc
    have hne : (SB (pf (Equiv.swap 1 3) F) a 3).Nonempty := by
      rw [SB_pf _ (by decide)]
      have : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
      rw [this]; exact h1
    obtain ⟨b, hb⟩ := coreK3 h' hc' hne
    exact ⟨b, by rwa [cc_swap13, cc_swap13] at hb⟩
  · have h2 : (SB F a 2).Nonempty := by
      by_contra h2
      apply htt_pos
      unfold tt
      rw [Finset.not_nonempty_iff_eq_empty] at h1 h2 h3
      rw [h1, h2, h3]; rfl
    have h' := star_pf (Equiv.swap 2 3) (by decide) h
    have hc' : cc (pf (Equiv.swap 2 3) F) a ≤ q - 2 := by rw [cc_swap23]; exact hc
    have hne : (SB (pf (Equiv.swap 2 3) F) a 3).Nonempty := by
      rw [SB_pf _ (by decide)]
      have : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
      rw [this]; exact h2
    obtain ⟨b, hb⟩ := coreK3 h' hc' hne
    exact ⟨b, by rwa [cc_swap23, cc_swap23] at hb⟩

/-- Star case: Σ_a c_a ≥ q(q−1). -/
theorem star_sum : (q : ℤ) * (q - 1) ≤ ∑ a, cc F a := by
  classical
  have hq := h.q2
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (cc F) hne
  by_cases hmin : (q : ℤ) - 1 ≤ cc F a
  · calc (q : ℤ) * (q - 1) = ∑ _x : Fin q, ((q : ℤ) - 1) := by simp; ring
      _ ≤ ∑ x, cc F x := Finset.sum_le_sum (fun x _ => hmin.trans (ha x (Finset.mem_univ _)))
  · push Not at hmin
    obtain ⟨b, hb⟩ := coreK_any h (a := a) (by linarith)
    have s1 := Finset.add_sum_erase Finset.univ (cc F) (Finset.mem_univ b)
    have s2 : ∑ x ∈ Finset.univ.erase b, cc F a ≤ ∑ x ∈ Finset.univ.erase b, cc F x :=
      Finset.sum_le_sum (fun x _ => ha x (Finset.mem_univ _))
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at s2
    push_cast [show 1 ≤ q by omega] at s2
    linarith

theorem star_main : q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 :=
  reduce_sum (by have := h.q2; omega) (cnt2_star h) (star_sum h)

end

/-- **The conjectured bound in the star case.** -/
theorem star_case (hq : 2 ≤ q) {F : Finset (Cube q 4)} (hP : IsPartition F) (hR : ¬ Reducible F)
    (hT : Tight F) (c : Fin 4) (hc : ∀ s ∈ F, TwoFix s → s c ≠ none) :
    q * cnt F 2 ≤ cnt F 0 + q * (q - 1) ^ 2 := by
  have h : Star (pf (Equiv.swap c 0) F) :=
    { q2 := hq
      part := part_pf _ hP
      irr := irr_pf _ hR
      tight := tight_pf _ hT
      st := by
        intro s hs hD
        have h1 := hc _ (mem_pf.mp hs) (twofix_comp _ hD)
        simpa using h1 }
  have := star_main h
  rwa [cnt_pf, cnt_pf] at this

end SubcubeFour.Main

open SubcubeFour.Main in
/-- **Main theorem**: Conjecture 4 of FHK+ for n = 4. -/
theorem APos : QPos := by
  rw [QPos_iff]
  intro q hq F hP hR hT
  by_cases hst : ∃ c, ∀ s ∈ F, TwoFix s → s c ≠ none
  · obtain ⟨c, hc⟩ := hst
    exact star_case hq hP hR hT c hc
  · push Not at hst
    rcases star_or_triangle (by omega) hP with ⟨c, hc⟩ | ⟨k, hk⟩
    · obtain ⟨s, hsF, hD, hsc⟩ := hst c
      exact absurd hsc (hc s hsF hD)
    · exact tri_case hq hP hR hT k hk hst

#print axioms APos

/-! ## Final checks -/
#check (APos : QPos)
#print axioms card_lower2
#print axioms SubcubeFour.Main.tri_case
#print axioms SubcubeFour.Main.star_case
#print axioms APos

/-! ## Supplementary statements

The declarations below are not used in the proof of `APos`. They formalize remarks made in the
accompanying paper: the bound on the dimension of parts for every n ≥ 2, and the strong form of the
star/triangle dichotomy for n = 4. -/

namespace SubcubeFour.Extra

open Subcube SubcubeFour SubcubeFour.Volume SubcubeFour.Structure Finset

variable {q n : ℕ}

/-- For every n ≥ 2, every part of a tight irreducible subcube partition of `{0,…,q−1}^n` has at
most n − 2 free coordinates (no part has dimension n − 1 or n). For n = 4 this is `nstar_le_two`. -/
theorem nstar_add_two_le {F : Finset (Cube q n)} (hq : 2 ≤ q) (hn : 2 ≤ n) (hP : IsPartition F)
    (hR : ¬ Reducible F) (hT : Tight F) {s : Cube q n} (hs : s ∈ F) : nstar s + 2 ≤ n := by
  classical
  by_contra hcon
  replace hcon := Nat.lt_of_not_le hcon
  have hfix : (univ.filter (fun i => s i ≠ none)).card ≤ 1 := by
    show (univ.filter (fun i => ¬ s i = none)).card ≤ 1
    have h := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => s i = none)
    simp only [card_univ, Fintype.card_fin] at h
    unfold nstar at hcon
    omega
  rcases Nat.lt_or_ge (univ.filter (fun i => s i ≠ none)).card 1 with h0 | h1
  · -- all coordinates free
    have hall : ∀ j, s j = none := by
      intro j
      by_contra hj
      have hmem : j ∈ univ.filter (fun i => s i ≠ none) := by simp [hj]
      have := Finset.card_pos.2 ⟨j, hmem⟩
      omega
    obtain ⟨t, ht, ht0⟩ := hT ⟨0, by omega⟩
    have hts : t ≠ s := by
      rintro rfl
      exact ht0 (hall _)
    have hmem : pt t (⟨0, by omega⟩ : Fin q) ∈ s.pts := by
      rw [mem_pts_iff]; intro j; left; exact hall j
    exact hts (eq_of_mem_mem hP ht hs (pt_mem t _) hmem)
  · -- exactly one coordinate i fixed
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (le_antisymm hfix h1)
    have hsi : s i ≠ none := by
      have hmem : i ∈ univ.filter (fun j => s j ≠ none) := by
        rw [hi]; exact Finset.mem_singleton_self i
      simpa using hmem
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hsi
    have hs' : ∀ j, j ≠ i → s j = none := by
      intro j hj
      by_contra hne
      have hmem : j ∈ univ.filter (fun k => s k ≠ none) := by simp [hne]
      rw [hi, Finset.mem_singleton] at hmem
      exact hj hmem
    have hother : ∀ t ∈ F, t ≠ s → ∃ c, c ≠ b ∧ t i = some c := by
      intro t ht hts
      by_cases h : t i = none ∨ t i = some b
      · exfalso
        obtain ⟨h1, h2⟩ := meets_of_star3 hb hs' h
        exact hts (eq_of_mem_mem hP ht hs h2 h1)
      · have h1 : t i ≠ none := fun h' => h (Or.inl h')
        have h2 : t i ≠ some b := fun h' => h (Or.inr h')
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h1
        refine ⟨c, ?_, hc⟩
        rintro rfl
        exact h2 hc
    obtain ⟨c, hcb⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) b
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩
    obtain ⟨u, hu, v, hv, huv, hui, hvi⟩ := regular hq hP hR hT i j hji c
    apply hR
    refine ⟨F.filter (fun t => t i = some c), Finset.filter_subset _ _, ?_, ?_,
      Function.update (fun _ => none) i (some c), ?_⟩
    · exact Finset.one_lt_card.2 ⟨u, Finset.mem_filter.2 ⟨hu, hui⟩, v,
        Finset.mem_filter.2 ⟨hv, hvi⟩, huv⟩
    · apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hsF : s ∈ F.filter (fun t => t i = some c) := by rw [heq]; exact hs
      rw [(Finset.mem_filter.1 hsF).2] at hb
      exact hcb (Option.some.inj hb)
    · apply Set.ext
      intro y
      constructor
      · intro hy
        have hyc : y i = c := val_of_some (by simp) hy
        obtain ⟨t, ht, hyt⟩ := hP.2 y
        have hts : t ≠ s := by
          rintro rfl
          exact hcb (hyc.symm.trans (val_of_some hb hyt))
        obtain ⟨d, _, hd⟩ := hother t ht hts
        have hyd := val_of_some hd hyt
        refine Set.mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, hyt⟩
        rw [hd, ← hyd, hyc]
      · intro hy
        obtain ⟨t, htG, hyt⟩ := Set.mem_iUnion₂.1 hy
        have hyc := val_of_some (Finset.mem_filter.1 htG).2 hyt
        rw [mem_pts_iff]
        intro k
        by_cases hk : k = i
        · subst hk; right; simp [hyc]
        · left; rw [Function.update_of_ne hk]

/-- The sets of fixed coordinates of two parts of dimension n − 2 meet (pairwise intersection of
the fixed pairs of the planes for n = 4). -/
theorem planes_share_fixed (hq : 0 < q) {F : Finset (Cube q n)} (hP : IsPartition F)
    {s t : Cube q n} (hs : s ∈ F) (ht : t ∈ F) (hD : TwoFix s) :
    ∃ i, s i ≠ none ∧ t i ≠ none :=
  share_fixed' hq hP hs ht hD

/-- A part fixing exactly two coordinates and free at `m` fixes exactly two of the three other
coordinates `i, j, k`. -/
theorem two_of_three {s : Cube q n} (hD : TwoFix s) {i j k m : Fin n}
    (hcov : ∀ x, x = i ∨ x = j ∨ x = k ∨ x = m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hm : s m = none) :
    (s i ≠ none ∧ s j ≠ none ∧ s k = none) ∨ (s i ≠ none ∧ s k ≠ none ∧ s j = none) ∨
      (s j ≠ none ∧ s k ≠ none ∧ s i = none) := by
  obtain ⟨a, b, hab, ha, hb, hrest⟩ := hD
  have ham : a ≠ m := fun h => ha (h ▸ hm)
  have hbm : b ≠ m := fun h => hb (h ▸ hm)
  rcases hcov a with rfl | rfl | rfl | rfl <;> rcases hcov b with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | exact absurd rfl ham
    | exact absurd rfl hbm
    | exact Or.inl ⟨ha, hb, hrest _ (Ne.symm hik) (Ne.symm hjk)⟩
    | exact Or.inl ⟨hb, ha, hrest _ (Ne.symm hjk) (Ne.symm hik)⟩
    | exact Or.inr (Or.inl ⟨ha, hb, hrest _ (Ne.symm hij) hjk⟩)
    | exact Or.inr (Or.inl ⟨hb, ha, hrest _ hjk (Ne.symm hij)⟩)
    | exact Or.inr (Or.inr ⟨ha, hb, hrest _ hij hik⟩)
    | exact Or.inr (Or.inr ⟨hb, ha, hrest _ hik hij⟩)

theorem others4 : ∀ m : Fin 4, ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ m ≠ i ∧ m ≠ j ∧ m ≠ k ∧
    ∀ x, x = i ∨ x = j ∨ x = k ∨ x = m := by decide

/-- Strong form of the star/triangle dichotomy for n = 4. Either some coordinate is fixed by all
planes (star), or there are distinct coordinates `i, j, k, m` such that `m` is free in every plane,
every plane fixes exactly one of the pairs `{i,j}`, `{i,k}`, `{j,k}`, and each of the three pairs
is fixed by some plane (triangle). -/
theorem star_or_triangle_strong (hq : 0 < q) {F : Finset (Cube q 4)} (hP : IsPartition F) :
    (∃ c, ∀ s ∈ F, TwoFix s → s c ≠ none) ∨
    (∃ i j k m : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ m ≠ i ∧ m ≠ j ∧ m ≠ k ∧
      (∀ s ∈ F, TwoFix s → s m = none ∧
        ((s i ≠ none ∧ s j ≠ none ∧ s k = none) ∨ (s i ≠ none ∧ s k ≠ none ∧ s j = none) ∨
          (s j ≠ none ∧ s k ≠ none ∧ s i = none))) ∧
      (∃ s ∈ F, TwoFix s ∧ s i ≠ none ∧ s j ≠ none) ∧
      (∃ s ∈ F, TwoFix s ∧ s i ≠ none ∧ s k ≠ none) ∧
      (∃ s ∈ F, TwoFix s ∧ s j ≠ none ∧ s k ≠ none)) := by
  by_cases hstar : ∃ c, ∀ s ∈ F, TwoFix s → s c ≠ none
  · exact Or.inl hstar
  right
  have hfree : ∀ c, ∃ s ∈ F, TwoFix s ∧ s c = none := by
    intro c
    by_contra h
    exact hstar ⟨c, fun s hs hD hsc => h ⟨s, hs, hD, hsc⟩⟩
  obtain ⟨m, hm⟩ := (star_or_triangle hq hP).resolve_left hstar
  obtain ⟨i, j, k, hij, hik, hjk, hmi, hmj, hmk, hcov⟩ := others4 m
  have hpl : ∀ s ∈ F, TwoFix s →
      (s i ≠ none ∧ s j ≠ none ∧ s k = none) ∨ (s i ≠ none ∧ s k ≠ none ∧ s j = none) ∨
        (s j ≠ none ∧ s k ≠ none ∧ s i = none) :=
    fun s hs hD => two_of_three hD hcov hij hik hjk (hm s hs hD)
  refine ⟨i, j, k, m, hij, hik, hjk, hmi, hmj, hmk, fun s hs hD => ⟨hm s hs hD, hpl s hs hD⟩,
    ?_, ?_, ?_⟩
  · obtain ⟨s, hs, hD, hsk⟩ := hfree k
    refine ⟨s, hs, hD, ?_⟩
    rcases hpl s hs hD with h | h | h
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hsk h.2.1
    · exact absurd hsk h.2.1
  · obtain ⟨s, hs, hD, hsj⟩ := hfree j
    refine ⟨s, hs, hD, ?_⟩
    rcases hpl s hs hD with h | h | h
    · exact absurd hsj h.2.1
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hsj h.1
  · obtain ⟨s, hs, hD, hsi⟩ := hfree i
    refine ⟨s, hs, hD, ?_⟩
    rcases hpl s hs hD with h | h | h
    · exact absurd hsi h.1
    · exact absurd hsi h.1
    · exact ⟨h.1, h.2.1⟩

end SubcubeFour.Extra

#print axioms SubcubeFour.Extra.nstar_add_two_le
#print axioms SubcubeFour.Extra.planes_share_fixed
#print axioms SubcubeFour.Extra.star_or_triangle_strong

/-! # The upper bound: tight irreducible partitions of size `(n − 1)q(q − 1) + 1`

This part of the file proves that the bound in `QPos` is attained for every `q ≥ 2`, and more
generally Theorem 3.3 of the paper: for every `n ≥ 3` and `q ≥ 2` there is a tight irreducible
subcube partition of `{0,…,q−1}^n` with `(n − 1)q(q − 1) + 1` parts.

The construction is the one of the paper. A binary tight irreducible partition `A m` of
`{0,1}^(m+3)` with weight vector `1, m + 2, m + 2, 0, …, 0` (Theorem 2.29 of the paper) is built
by repeated gluing (Lemma 2.18 of the paper), and then expanded by the map
`{0,…,q−1} → {0,1}` sending `0` to `0` and every other value to `1` (Lemma 3.2 of the paper).

* `expand_isPartition`, `expand_tight`, `expand_irreducible`, `card_expand`: Lemma 3.2.
* `glue_isPartition`, `glue_tight`, `glue_irreducible`: Lemma 2.18.
* `A_spec`, `A_weight`: Theorem 2.29.
* `upper_bound_general`: Theorem 3.3; `upper_bound`: the case `n = 4`. -/

namespace SubcubeFour.Upper

open Subcube

/-! ## Expansion of a binary partition (Lemma 3.2 of the paper) -/

section Expansion

variable {q n : ℕ}

/-- The map `{0,…,q−1} → {0,1}` sending `0` to `0` and every other value to `1`. -/
def phi (a : Fin q) : Fin 2 := if a.val = 0 then 0 else 1

/-- `phi` applied to every coordinate of a subcube (a star stays a star). -/
def proj (t : Cube q n) : Cube 2 n := fun i => (t i).map phi

/-- The expansion of a family of binary subcubes: all subcubes of `{0,…,q−1}^n` whose image
under `proj` belongs to the family. -/
def expand (q : ℕ) (P : Finset (Cube 2 n)) : Finset (Cube q n) :=
  Finset.univ.filter (fun t => proj t ∈ P)

theorem mem_expand {P : Finset (Cube 2 n)} {t : Cube q n} : t ∈ expand q P ↔ proj t ∈ P := by
  simp [expand]

theorem proj_mem_pts {t : Cube q n} {x : Fin n → Fin q} (hx : x ∈ t.pts) :
    (fun i => phi (x i)) ∈ (proj t).pts := by
  intro i
  rcases hx i with h | h
  · left
    simp [proj, h]
  · right
    simp [proj, h]

/-- If the points of `s` lie in `c`, then every coordinate fixed by `c` is fixed by `s` to the
same value. -/
theorem fix_of_subset (hq : 2 ≤ q) {s c : Cube q n} (h : s.pts ⊆ c.pts) (i : Fin n) :
    c i = none ∨ c i = s i := by
  rcases hci : c i with _ | b
  · exact Or.inl rfl
  · right
    obtain ⟨b', hb'⟩ : ∃ b' : Fin q, b' ≠ b := by
      by_cases hb : b = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hb]
        simp [Fin.ext_iff]
      · exact ⟨⟨0, by omega⟩, fun h' => hb h'.symm⟩
    let x : Fin n → Fin q := fun j => (s j).getD b'
    have hx : x ∈ s.pts := by
      intro j
      cases h : s j <;> simp [x, h]
    rcases h hx i with h1 | h1
    · rw [hci] at h1
      cases h1
    · rw [hci] at h1
      simp only [x, Option.some.injEq] at h1
      cases hsi : s i with
      | none =>
        rw [hsi] at h1
        exact absurd h1.symm hb'
      | some v =>
        rw [hsi] at h1
        simp only [Option.getD_some] at h1
        rw [h1]

/-- The expansion of a partition is a partition (Lemma 3.2 (a) of the paper). -/
theorem expand_isPartition {P : Finset (Cube 2 n)} (hP : IsPartition P) :
    IsPartition (expand q P) := by
  refine ⟨?_, ?_⟩
  · intro t ht t' ht' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hne
    have hpe : proj t = proj t' := by
      by_contra hne'
      exact Set.disjoint_left.1 (hP.1 _ (mem_expand.1 ht) _ (mem_expand.1 ht') hne')
        (proj_mem_pts hx) (proj_mem_pts hx')
    funext i
    have hi := congrFun hpe i
    rcases hx i with h | h <;> rcases hx' i with h' | h'
    · rw [h, h']
    · simp [proj, h, h'] at hi
    · simp [proj, h, h'] at hi
    · rw [h, h']
  · intro x
    obtain ⟨s, hs, hxs⟩ := hP.2 (fun i => phi (x i))
    refine ⟨fun i => (s i).map (fun _ => x i), ?_, ?_⟩
    · rw [mem_expand]
      convert hs using 1
      funext i
      rcases hxs i with h | h <;> simp [proj, h]
    · intro i
      cases h : s i <;> simp [h]

/-- A value of `{0,…,q−1}` over each binary value. -/
def lift0 (hq : 2 ≤ q) (b : Fin 2) : Fin q := if b = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩

@[simp] theorem phi_lift0 (hq : 2 ≤ q) (b : Fin 2) : phi (lift0 hq b) = b := by
  fin_cases b <;> simp [lift0, phi]

/-- The expansion of a tight family is tight (Lemma 3.2 (b) of the paper). -/
theorem expand_tight (hq : 2 ≤ q) {P : Finset (Cube 2 n)} (hT : Tight P) :
    Tight (expand q P) := by
  intro i
  obtain ⟨s, hs, hsi⟩ := hT i
  refine ⟨fun j => (s j).map (lift0 hq), ?_, ?_⟩
  · rw [mem_expand]
    convert hs using 1
    funext j
    cases h : s j <;> simp [proj, h]
  · cases h : s i <;> simp_all

/-- The expansion of an irreducible partition is irreducible (Lemma 3.2 (c) of the paper). -/
theorem expand_irreducible (hq : 2 ≤ q) {P : Finset (Cube 2 n)} (hP : IsPartition P)
    (hR : ¬ Reducible P) : ¬ Reducible (expand q P) := by
  rintro ⟨G, hGE, h1, h2, c, hc⟩
  have hsub : ∀ t ∈ G, t.pts ⊆ c.pts := by
    intro t ht x hx
    rw [hc]
    exact Set.mem_biUnion ht hx
  have hfix : ∀ t ∈ G, ∀ i, c i = none ∨ c i = t i := fun t ht => fix_of_subset hq (hsub t ht)
  have hHP : G.image proj ⊆ P := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    exact mem_expand.1 (hGE ht)
  -- the union of the images is the image of `c`
  have hHc : (proj c).pts = ⋃ s ∈ G.image proj, s.pts := by
    ext y
    constructor
    · intro hy
      let x : Fin n → Fin q := fun i => (c i).getD (lift0 hq (y i))
      have hx : x ∈ c.pts := by
        intro i
        cases h : c i <;> simp [x, h]
      rw [hc] at hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
      have hyx : (fun i => phi (x i)) = y := by
        funext i
        cases hci : c i with
        | none => simp [x, hci]
        | some a =>
          rcases hy i with h | h
          · simp [proj, hci] at h
          · simp only [proj, hci, Option.map_some, Option.some.injEq] at h
            simp [x, hci, h]
      refine Set.mem_iUnion₂.2 ⟨proj t, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [← hyx]
      exact proj_mem_pts hxt
    · intro hy
      obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      intro i
      rcases hfix t ht i with h | h
      · left
        simp [proj, h]
      · rw [show proj c i = proj t i by simp [proj, h]]
        exact hys i
  have hnot : ¬ (1 < (G.image proj).card ∧ (G.image proj).card < P.card) :=
    fun h => hR ⟨G.image proj, hHP, h.1, h.2, proj c, hHc⟩
  by_cases hcard : (G.image proj).card < P.card
  · -- one image: every member of `G` equals `c`
    have hle : (G.image proj).card ≤ 1 := by
      by_contra h
      exact hnot ⟨by omega, hcard⟩
    have hall : ∀ t ∈ G, t = c := by
      intro t ht
      have hHt : G.image proj = {proj t} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image_of_mem _ ht, ?_⟩
        intro s hs
        exact Finset.card_le_one.1 hle _ hs _ (Finset.mem_image_of_mem _ ht)
      have hpts : (proj c).pts = (proj t).pts := by
        rw [hHc, hHt]
        simp
      have hfix2 := fix_of_subset (le_refl 2) (le_of_eq hpts)
      funext i
      rcases hfix t ht i with h | h
      · have hti : proj t i = none := by
          rcases hfix2 i with h' | h'
          · exact h'
          · rw [h']
            simp [proj, h]
        simp only [proj, Option.map_eq_none_iff] at hti
        rw [h, hti]
      · exact h.symm
    have hGc : G ⊆ {c} := fun t ht => Finset.mem_singleton.2 (hall t ht)
    have := Finset.card_le_card hGc
    simp at this
    omega
  · -- all images: `c` is the whole cube, so `G` is everything
    have hHeq : G.image proj = P := Finset.eq_of_subset_of_card_le hHP (by omega)
    have hcnone : ∀ i, c i = none := by
      intro i
      by_contra hne
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
      let y : Fin n → Fin 2 := fun _ => if phi a = 0 then 1 else 0
      obtain ⟨s, hs, hys⟩ := hP.2 y
      have hy : y ∈ (proj c).pts := by
        rw [hHc, hHeq]
        exact Set.mem_iUnion₂.2 ⟨s, hs, hys⟩
      rcases hy i with h | h
      · simp [proj, ha] at h
      · simp only [proj, ha, Option.map_some, Option.some.injEq, y] at h
        generalize phi a = b at h
        fin_cases b <;> simp at h
    have hEG : expand q P ⊆ G := by
      intro t ht
      let x : Fin n → Fin q := fun j => (t j).getD ⟨0, by omega⟩
      have hxt : x ∈ t.pts := by
        intro j
        cases h : t j <;> simp [x, h]
      have hxc : x ∈ c.pts := fun j => Or.inl (hcnone j)
      rw [hc] at hxc
      obtain ⟨t', ht', hxt'⟩ := Set.mem_iUnion₂.1 hxc
      by_contra htG
      have hne : t ≠ t' := fun h => htG (h ▸ ht')
      exact Set.disjoint_left.1 ((expand_isPartition hP).1 t ht t' (hGE ht') hne) hxt hxt'
    have := Finset.card_le_card hEG
    omega

/-- The number of values of a coordinate of an expanded subcube over a binary coordinate. -/
def w (q : ℕ) : Option (Fin 2) → ℕ
  | none => 1
  | some b => if b = 0 then 1 else q - 1

theorem card_opt (hq : 2 ≤ q) (o : Option (Fin 2)) :
    (Finset.univ.filter (fun a : Option (Fin q) => a.map phi = o)).card = w q o := by
  cases o with
  | none =>
    have : Finset.univ.filter (fun a : Option (Fin q) => a.map phi = none) = {none} := by
      ext a
      cases a <;> simp
    rw [this]
    rfl
  | some b =>
    have hmap : Finset.univ.filter (fun a : Option (Fin q) => a.map phi = some b) =
        (Finset.univ.filter (fun a : Fin q => phi a = b)).map Function.Embedding.some := by
      ext a
      cases a <;> simp
    rw [hmap, Finset.card_map]
    fin_cases b
    · change (Finset.univ.filter (fun a : Fin q => phi a = 0)).card = w q (some 0)
      have : Finset.univ.filter (fun a : Fin q => phi a = 0) = {⟨0, by omega⟩} := by
        ext a
        simp [phi, Fin.ext_iff]
      rw [this]
      rfl
    · change (Finset.univ.filter (fun a : Fin q => phi a = 1)).card = w q (some 1)
      have : Finset.univ.filter (fun a : Fin q => phi a = 1) = Finset.univ.erase ⟨0, by omega⟩ := by
        ext a
        simp [phi, Fin.ext_iff]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl

/-- The size of the expansion: a binary subcube with `k` coordinates fixed to `1` gives
`(q − 1) ^ k` subcubes. -/
theorem card_expand (hq : 2 ≤ q) (P : Finset (Cube 2 n)) :
    (expand q P).card = ∑ s ∈ P, ∏ i, w q (s i) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := P) (fun t ht => mem_expand.1 ht)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have : (expand q P).filter (fun t => proj t = s) =
      Fintype.piFinset (fun i => Finset.univ.filter (fun a : Option (Fin q) => a.map phi = s i)) := by
    ext t
    simp only [expand, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, h⟩ i
      exact congrFun h i
    · intro h
      have : proj t = s := funext h
      exact ⟨this ▸ hs, this⟩
  rw [this, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ => card_opt hq (s i)

/-- Lemma 3.2 of the paper, for the map `phi`: the expansion of a binary tight irreducible
partition is a tight irreducible partition, of the size given by `card_expand`. -/
theorem expand_spec (hq : 2 ≤ q) {P : Finset (Cube 2 n)} (hP : IsPartition P)
    (hR : ¬ Reducible P) (hT : Tight P) :
    IsPartition (expand q P) ∧ ¬ Reducible (expand q P) ∧ Tight (expand q P) ∧
      (expand q P).card = ∑ s ∈ P, ∏ i, w q (s i) :=
  ⟨expand_isPartition hP, expand_irreducible hq hP hR, expand_tight hq hT, card_expand hq P⟩

end Expansion

/-! ## Facts about subcubes and partitions -/

section Basic

variable {q n : ℕ}

/-- A point of a subcube (free coordinates set to `0`). -/
def pt (hq : 2 ≤ q) (t : Cube q n) : Fin n → Fin q := fun j => (t j).getD ⟨0, by omega⟩

theorem pt_mem (hq : 2 ≤ q) (t : Cube q n) : pt hq t ∈ t.pts := by
  intro j
  cases h : t j <;> simp [pt, h]

theorem eq_of_mem_of_mem {F : Finset (Cube q n)} (hP : IsPartition F) {s t : Cube q n}
    (hs : s ∈ F) (ht : t ∈ F) {x : Fin n → Fin q} (hxs : x ∈ s.pts) (hxt : x ∈ t.pts) :
    s = t := by
  by_contra h
  exact Set.disjoint_left.1 (hP.1 s hs t ht h) hxs hxt

/-- A subfamily of a partition that covers the whole cube is the whole partition. -/
theorem sub_of_cover (hq : 2 ≤ q) {F K : Finset (Cube q n)} (hP : IsPartition F) (hK : K ⊆ F)
    (hcov : ∀ x, ∃ s ∈ K, x ∈ s.pts) : F ⊆ K := by
  intro t ht
  obtain ⟨s, hs, hxs⟩ := hcov (pt hq t)
  rw [eq_of_mem_of_mem hP ht (hK hs) (pt_mem hq t) hxs]
  exact hs

/-- Two subcubes with the same points are equal. -/
theorem pts_inj (hq : 2 ≤ q) {s t : Cube q n} (h : s.pts = t.pts) : s = t := by
  funext i
  rcases fix_of_subset hq (le_of_eq h) i with h1 | h1
  · rcases fix_of_subset hq (le_of_eq h.symm) i with h2 | h2
    · rw [h1, h2]
    · exact h2
  · exact h1.symm

end Basic

/-! ## Gluing two binary partitions (Lemma 2.18 of the paper, new coordinate in front) -/

section Glue

variable {n : ℕ}

/-- Drop the first coordinate of a point. -/
def tl (x : Fin (n + 1) → Fin 2) : Fin n → Fin 2 := fun i => x i.succ

/-- Drop the first coordinate of a subcube. -/
def tlc (g : Cube 2 (n + 1)) : Cube 2 n := fun i => g i.succ

/-- Put a new first coordinate in front of a binary subcube. -/
def cons (a : Option (Fin 2)) (s : Cube 2 n) : Cube 2 (n + 1) := Fin.cons a s

@[simp] theorem cons_zero (a : Option (Fin 2)) (s : Cube 2 n) : cons a s 0 = a := rfl

@[simp] theorem cons_succ (a : Option (Fin 2)) (s : Cube 2 n) (i : Fin n) :
    cons a s i.succ = s i := by
  simp [cons]

@[simp] theorem tl_cons (a : Option (Fin 2)) (s : Cube 2 n) : tlc (cons a s) = s := by
  funext i
  simp [tlc]

@[simp] theorem tl_fin_cons (b : Fin 2) (z : Fin n → Fin 2) :
    tl (Fin.cons b z : Fin (n + 1) → Fin 2) = z := by
  funext i
  simp [tl]

theorem cons_tl (g : Cube 2 (n + 1)) : cons (g 0) (tlc g) = g := Fin.cons_self_tail g

theorem cons_injective (a : Option (Fin 2)) : Function.Injective (cons (n := n) a) := by
  intro s s' h
  simpa using congrArg tlc h

theorem mem_pts_succ {g : Cube 2 (n + 1)} {x : Fin (n + 1) → Fin 2} :
    x ∈ g.pts ↔ (g 0 = none ∨ g 0 = some (x 0)) ∧ tl x ∈ (tlc g).pts := by
  simp only [Cube.pts, Set.mem_ofPred_eq, tl, tlc]
  exact Fin.forall_fin_succ

theorem fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  have : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  exact this b

/-- The glued family: `0x` for `x ∈ F0 \ F1`, `1x` for `x ∈ F1 \ F0`, `∗x` for `x ∈ F0 ∩ F1`. -/
def glue (F0 F1 : Finset (Cube 2 n)) : Finset (Cube 2 (n + 1)) :=
  (F0 \ F1).image (cons (some 0)) ∪ (F1 \ F0).image (cons (some 1)) ∪
    (F0 ∩ F1).image (cons none)

theorem mem_glue {F0 F1 : Finset (Cube 2 n)} {g : Cube 2 (n + 1)} :
    g ∈ glue F0 F1 ↔ ((tlc g ∈ F0 ↔ (g 0 = none ∨ g 0 = some 0)) ∧
      (tlc g ∈ F1 ↔ (g 0 = none ∨ g 0 = some 1))) := by
  constructor
  · intro h
    simp only [glue, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_inter] at h
    rcases h with (⟨s, ⟨h0, h1⟩, rfl⟩ | ⟨s, ⟨h1, h0⟩, rfl⟩) | ⟨s, ⟨h0, h1⟩, rfl⟩ <;>
      simp [h0, h1]
  · rintro ⟨h0, h1⟩
    simp only [glue, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter]
    rcases hg : g 0 with _ | b
    · rw [hg] at h0 h1
      right
      exact ⟨tlc g, ⟨h0.2 (Or.inl rfl), h1.2 (Or.inl rfl)⟩, by rw [← hg, cons_tl]⟩
    · rw [hg] at h0 h1
      rcases fin_two_cases b with rfl | rfl
      · left; left
        exact ⟨tlc g, ⟨h0.2 (Or.inr rfl), fun h => by simpa using h1.1 h⟩, by rw [← hg, cons_tl]⟩
      · left; right
        exact ⟨tlc g, ⟨h1.2 (Or.inr rfl), fun h => by simpa using h0.1 h⟩, by rw [← hg, cons_tl]⟩

/-- Lemma 2.18 (a) of the paper. -/
theorem glue_isPartition {F0 F1 : Finset (Cube 2 n)} (h0 : IsPartition F0)
    (h1 : IsPartition F1) : IsPartition (glue F0 F1) := by
  refine ⟨?_, ?_⟩
  · intro g hg g' hg' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hne
    rw [mem_pts_succ] at hx hx'
    rw [mem_glue] at hg hg'
    obtain ⟨hx0, hxt⟩ := hx
    obtain ⟨hx0', hxt'⟩ := hx'
    have key : ∀ F : Finset (Cube 2 n), IsPartition F → tlc g ∈ F → tlc g' ∈ F → tlc g = tlc g' :=
      fun F hF ha hb => eq_of_mem_of_mem hF ha hb hxt hxt'
    have hb := fin_two_cases (x 0)
    have ht : tlc g = tlc g' := by
      rcases hb with hb | hb <;> rw [hb] at hx0 hx0'
      · exact key F0 h0 (hg.1.2 hx0) (hg'.1.2 hx0')
      · exact key F1 h1 (hg.2.2 hx0) (hg'.2.2 hx0')
    have hh : g 0 = g' 0 := by
      rw [ht] at hg
      rcases hb with hb | hb <;> rw [hb] at hx0 hx0' <;>
        rcases hx0 with a | a <;> rcases hx0' with a' | a' <;> simp_all
    rw [← cons_tl g, ← cons_tl g', ht, hh]
  · intro x
    rcases fin_two_cases (x 0) with hb | hb
    · obtain ⟨s, hs, hxs⟩ := h0.2 (tl x)
      by_cases hs1 : s ∈ F1
      · refine ⟨cons none s, ?_, ?_⟩
        · rw [mem_glue]; simp [hs, hs1]
        · rw [mem_pts_succ]; simp [hxs]
      · refine ⟨cons (some 0) s, ?_, ?_⟩
        · rw [mem_glue]; simp [hs, hs1]
        · rw [mem_pts_succ]; simp [hxs, hb]
    · obtain ⟨s, hs, hxs⟩ := h1.2 (tl x)
      by_cases hs0 : s ∈ F0
      · refine ⟨cons none s, ?_, ?_⟩
        · rw [mem_glue]; simp [hs, hs0]
        · rw [mem_pts_succ]; simp [hxs]
      · refine ⟨cons (some 1) s, ?_, ?_⟩
        · rw [mem_glue]; simp [hs, hs0]
        · rw [mem_pts_succ]; simp [hxs, hb]

/-- Lemma 2.18 (b) of the paper. -/
theorem glue_tight {F0 F1 : Finset (Cube 2 n)} (hT : Tight F0) (hd : ∃ s, s ∈ F1 ∧ s ∉ F0) :
    Tight (glue F0 F1) := by
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · obtain ⟨s, hs1, hs0⟩ := hd
    exact ⟨cons (some 1) s, by rw [mem_glue]; simp [hs1, hs0], by simp⟩
  · obtain ⟨s, hs, hsj⟩ := hT j
    by_cases hs1 : s ∈ F1
    · exact ⟨cons none s, by rw [mem_glue]; simp [hs, hs1], by simpa using hsj⟩
    · exact ⟨cons (some 0) s, by rw [mem_glue]; simp [hs, hs1], by simpa using hsj⟩

/-- Lemma 2.18 (c) of the paper (with the roles of `F0` and `F1` exchanged): if `F0` is
irreducible, `F0 ∩ F1` is nonempty, and no two or more members of `F1 \ F0` have a subcube as
their union, then the glued partition is irreducible. -/
theorem glue_irreducible {F0 F1 : Finset (Cube 2 n)} (hP0 : IsPartition F0)
    (hP1 : IsPartition F1) (hR0 : ¬ Reducible F0) (hne : ∃ s, s ∈ F0 ∧ s ∈ F1)
    (h3 : ∀ K ⊆ F1 \ F0, 1 < K.card → ∀ c : Cube 2 n, c.pts ≠ ⋃ s ∈ K, s.pts) :
    ¬ Reducible (glue F0 F1) := by
  have hPG := glue_isPartition hP0 hP1
  rintro ⟨K, hKG, hK1, hK2, c, hc⟩
  have hsub : ∀ g ∈ K, g.pts ⊆ c.pts := by
    intro g hg x hx
    rw [hc]
    exact Set.mem_biUnion hg hx
  have hfix : ∀ g ∈ K, ∀ i, c i = none ∨ c i = g i :=
    fun g hg => fix_of_subset le_rfl (hsub g hg)
  have hmem0 : ∀ g ∈ K, (g 0 = none ∨ g 0 = some 0) → tlc g ∈ F0 :=
    fun g hg h => (mem_glue.1 (hKG hg)).1.2 h
  have hmem1 : ∀ g ∈ K, (g 0 = none ∨ g 0 = some 1) → tlc g ∈ F1 :=
    fun g hg h => (mem_glue.1 (hKG hg)).2.2 h
  -- the slices of `c`
  have hslice : ∀ b : Fin 2, (c 0 = none ∨ c 0 = some b) →
      (tlc c).pts = ⋃ s ∈ (K.filter (fun g => g 0 = none ∨ g 0 = some b)).image tlc, s.pts := by
    intro b hb
    ext z
    constructor
    · intro hz
      have hx : (Fin.cons b z : Fin (n + 1) → Fin 2) ∈ c.pts := by
        rw [mem_pts_succ]
        exact ⟨by simpa using hb, by simpa using hz⟩
      rw [hc] at hx
      obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hx
      rw [mem_pts_succ] at hxg
      refine Set.mem_iUnion₂.2 ⟨tlc g, Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨hg, by simpa using hxg.1⟩), by simpa using hxg.2⟩
    · intro hz
      obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
      have hg' := (Finset.mem_filter.1 hg).1
      intro i
      rcases hfix g hg' i.succ with h | h
      · left
        exact h
      · rw [show tlc c i = tlc g i from h]
        exact hzs i
  -- a family of subcubes with union `tlc c` and at most one member consists of `tlc c`
  have hone : ∀ L : Finset (Cube 2 n), (tlc c).pts = (⋃ s ∈ L, s.pts) → L.card ≤ 1 →
      tlc c ∈ L := by
    intro L hL hle
    have hx := pt_mem le_rfl (tlc c)
    rw [hL] at hx
    obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.1 hx
    have hLs : L = {s} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hs, fun t ht => Finset.card_le_one.1 hle _ ht _ hs⟩
    have : s.pts = (tlc c).pts := by
      rw [hL, hLs]
      simp
    rw [pts_inj le_rfl this] at hs
    exact hs
  rcases hc0 : c 0 with _ | b0
  · -- the first coordinate of `c` is free
    by_cases hy : ∀ i, tlc c i = none
    · have hcov : ∀ x, ∃ g ∈ K, x ∈ g.pts := by
        intro x
        have hx : x ∈ c.pts := by
          rw [mem_pts_succ]
          exact ⟨Or.inl hc0, fun i => Or.inl (hy i)⟩
        rw [hc] at hx
        obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hx
        exact ⟨g, hg, hxg⟩
      have := Finset.card_le_card (sub_of_cover le_rfl hPG hKG hcov)
      omega
    · simp only [not_forall] at hy
      obtain ⟨i0, hi0⟩ := hy
      have hK0c := hslice 0 (Or.inl hc0)
      have hK0F : (K.filter (fun g => g 0 = none ∨ g 0 = some 0)).image tlc ⊆ F0 := by
        intro s hs
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨hg1, hg2⟩ := Finset.mem_filter.1 hg
        exact hmem0 g hg1 hg2
      have hK0lt : ((K.filter (fun g => g 0 = none ∨ g 0 = some 0)).image tlc).card
          < F0.card := by
        apply Finset.card_lt_card
        refine ⟨hK0F, fun hsup => hi0 ?_⟩
        have heq := Finset.Subset.antisymm hK0F hsup
        have hall : Cube.pts (fun _ => none : Cube 2 n) ⊆ (tlc c).pts := by
          intro x _
          rw [hK0c, heq]
          obtain ⟨s, hs, hxs⟩ := hP0.2 x
          exact Set.mem_iUnion₂.2 ⟨s, hs, hxs⟩
        rcases fix_of_subset le_rfl hall i0 with h | h <;> exact h
      have hK0le : ((K.filter (fun g => g 0 = none ∨ g 0 = some 0)).image tlc).card ≤ 1 := by
        by_contra h
        exact hR0 ⟨_, hK0F, by omega, hK0lt, tlc c, hK0c⟩
      have hyK0 := hone _ hK0c hK0le
      have hK0y : ∀ s ∈ (K.filter (fun g => g 0 = none ∨ g 0 = some 0)).image tlc, s = tlc c :=
        fun s hs => Finset.card_le_one.1 hK0le _ hs _ hyK0
      obtain ⟨g0, hg0, hg0y⟩ := Finset.mem_image.1 hyK0
      obtain ⟨hg0K, hg0h⟩ := Finset.mem_filter.1 hg0
      rcases hg0h with h | h
      · -- the member over `tlc c` with a free first coordinate is `c` itself
        have hg0c : g0 = c := by
          rw [← cons_tl g0, ← cons_tl c, h, hc0, hg0y]
        have hKs : K ⊆ {g0} := by
          intro g hg
          rw [Finset.mem_singleton]
          have hx := pt_mem le_rfl g
          exact eq_of_mem_of_mem hPG (hKG hg) (hKG hg0K) hx (hg0c ▸ hsub g hg hx)
        have := Finset.card_le_card hKs
        simp at this
        omega
      · -- the member over `tlc c` is `0 (tlc c)`, so `tlc c ∉ F1`
        have hy1 : tlc c ∉ F1 := by
          intro hy1
          have := (mem_glue.1 (hKG hg0K)).2.1 (hg0y ▸ hy1)
          rw [h] at this
          simp at this
        have hK1c := hslice 1 (Or.inl hc0)
        have hK1F : (K.filter (fun g => g 0 = none ∨ g 0 = some 1)).image tlc ⊆ F1 \ F0 := by
          intro s hs
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
          obtain ⟨hg1, hg2⟩ := Finset.mem_filter.1 hg
          have hgF1 := hmem1 g hg1 hg2
          rcases hg2 with h2 | h2
          · exfalso
            have : tlc g = tlc c :=
              hK0y _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg1, Or.inl h2⟩))
            exact hy1 (this ▸ hgF1)
          · refine Finset.mem_sdiff.2 ⟨hgF1, fun hF0 => ?_⟩
            have := (mem_glue.1 (hKG hg1)).1.1 hF0
            rw [h2] at this
            simp at this
        have hK1le : ((K.filter (fun g => g 0 = none ∨ g 0 = some 1)).image tlc).card ≤ 1 := by
          by_contra hlt
          exact h3 _ hK1F (by omega) (tlc c) hK1c
        exact hy1 (Finset.mem_sdiff.1 (hK1F (hone _ hK1c hK1le))).1
  · -- the first coordinate of `c` is fixed
    have hhead : ∀ g ∈ K, g 0 = some b0 := by
      intro g hg
      rcases hfix g hg 0 with h | h
      · rw [hc0] at h
        cases h
      · rw [← h, hc0]
    have hfilt : K.filter (fun g => g 0 = none ∨ g 0 = some b0) = K :=
      Finset.filter_true_of_mem fun g hg => Or.inr (hhead g hg)
    have hKc := hslice b0 (Or.inr hc0)
    rw [hfilt] at hKc
    have hcard : (K.image tlc).card = K.card := by
      apply Finset.card_image_of_injOn
      intro g hg g' hg' h
      rw [← cons_tl g, ← cons_tl g', hhead g hg, hhead g' hg', h]
    rcases fin_two_cases b0 with rfl | rfl
    · have hsub0 : K.image tlc ⊆ F0 := by
        intro s hs
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
        exact hmem0 g hg (Or.inr (hhead g hg))
      obtain ⟨s, hs0, hs1⟩ := hne
      have hlt : (K.image tlc).card < F0.card := by
        apply Finset.card_lt_card
        refine ⟨hsub0, fun hsup => ?_⟩
        obtain ⟨g, hg, hgs⟩ := Finset.mem_image.1 (hsup hs0)
        have := (mem_glue.1 (hKG hg)).2.1 (hgs ▸ hs1)
        rw [hhead g hg] at this
        simp at this
      exact hR0 ⟨K.image tlc, hsub0, by omega, hlt, tlc c, hKc⟩
    · have hsub1 : K.image tlc ⊆ F1 \ F0 := by
        intro s hs
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
        refine Finset.mem_sdiff.2 ⟨hmem1 g hg (Or.inr (hhead g hg)), fun hF0 => ?_⟩
        have := (mem_glue.1 (hKG hg)).1.1 hF0
        rw [hhead g hg] at this
        simp at this
      exact h3 _ hsub1 (by omega) (tlc c) hKc

end Glue

/-! ## Decision procedures for small partitions

These declarations are copied from the companion file `Witness.lean`. -/

instance instDecMemPts {q n : ℕ} (s : Cube q n) : DecidablePred (· ∈ s.pts) :=
  fun x => inferInstanceAs (Decidable (∀ i, s i = none ∨ s i = some (x i)))

/-- The parts of `F` that are syntactically contained in `c` (they fix every coordinate fixed by
`c`, to the same value). -/
def H {q n : ℕ} (F : Finset (Cube q n)) (c : Cube q n) : Finset (Cube q n) :=
  F.filter (fun s => ∀ i, c i = none ∨ c i = s i)

/-- If the partition `F` is reducible, then `G` equals `H F c`, where `c` is the subcube that is
the union. Hence it suffices to range over `c`. -/
theorem reducible_imp {q n : ℕ} (hq : 2 ≤ q) {F : Finset (Cube q n)} (hP : IsPartition F)
    (hR : Reducible F) :
    ∃ c : Cube q n, 1 < (H F c).card ∧ (H F c).card < F.card ∧
      ∀ x, x ∈ c.pts → ∃ s ∈ H F c, x ∈ s.pts := by
  obtain ⟨G, hGF, h1, h2, c, hc⟩ := hR
  have hG : G = H F c := by
    ext s
    constructor
    · intro hs
      refine Finset.mem_filter.2 ⟨hGF hs, ?_⟩
      intro i
      rcases hci : c i with _ | b
      · exact Or.inl rfl
      · right
        obtain ⟨b', hb'⟩ : ∃ b' : Fin q, b' ≠ b := by
          by_cases h : b = ⟨0, by omega⟩
          · refine ⟨⟨1, by omega⟩, ?_⟩
            intro h'
            rw [h] at h'
            simp [Fin.ext_iff] at h'
          · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
        let x : Fin n → Fin q := fun j => (s j).getD b'
        have hx : x ∈ s.pts := by
          intro j
          cases h : s j <;> simp [x, h]
        have hxc : x ∈ c.pts := by
          rw [hc]
          exact Set.mem_biUnion hs hx
        rcases hxc i with h | h
        · rw [hci] at h
          cases h
        · rw [hci] at h
          simp only [x, Option.some.injEq] at h
          cases hsi : s i with
          | none =>
            rw [hsi] at h
            exact absurd h.symm (by simpa using hb')
          | some v =>
            rw [hsi] at h
            simp only [Option.getD_some] at h
            rw [h]
    · intro hs
      obtain ⟨hsF, hle⟩ := Finset.mem_filter.1 hs
      let x : Fin n → Fin q := fun j => (s j).getD ⟨0, by omega⟩
      have hx : x ∈ s.pts := by
        intro j
        cases h : s j <;> simp [x, h]
      have hxc : x ∈ c.pts := by
        intro j
        rcases hle j with h | h
        · exact Or.inl h
        · cases hs' : s j with
          | none => left; rw [h, hs']
          | some v => right; rw [h, hs']; simp [x, hs']
      rw [hc] at hxc
      obtain ⟨t, htG, hxt⟩ := Set.mem_iUnion₂.1 hxc
      by_contra hsG
      have hst : s ≠ t := fun h => hsG (h ▸ htG)
      exact Set.disjoint_left.1 (hP.1 s hsF t (hGF htG) hst) hx hxt
  refine ⟨c, hG ▸ h1, hG ▸ h2, ?_⟩
  intro x hx
  rw [hc] at hx
  obtain ⟨t, htG, hxt⟩ := Set.mem_iUnion₂.1 hx
  exact ⟨t, hG ▸ htG, hxt⟩

/-- A sufficient condition for irreducibility, in decidable form. -/
theorem not_reducible_of {q n : ℕ} (hq : 2 ≤ q) {F : Finset (Cube q n)} (hP : IsPartition F)
    (h : ∀ c : Cube q n, ¬ (1 < (H F c).card ∧ (H F c).card < F.card ∧
      ∀ x, x ∈ c.pts → ∃ s ∈ H F c, x ∈ s.pts)) : ¬ Reducible F := by
  intro hR
  obtain ⟨c, hc⟩ := reducible_imp hq hP hR
  exact h c hc

/-- A sufficient condition for being a partition, in decidable form (disjointness: some coordinate
is fixed by both subcubes, to different values). -/
theorem isPartition_of {q n : ℕ} {F : Finset (Cube q n)}
    (h1 : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ∃ i, ∃ a b : Fin q, s i = some a ∧ t i = some b ∧ a ≠ b)
    (h2 : ∀ x, ∃ s ∈ F, x ∈ s.pts) : IsPartition F := by
  refine ⟨?_, h2⟩
  intro s hs t ht hst
  obtain ⟨i, a, b, hsa, htb, hab⟩ := h1 s hs t ht hst
  rw [Set.disjoint_left]
  intro x hxs hxt
  rcases hxs i with h | h
  · rw [hsa] at h; cases h
  rcases hxt i with h' | h'
  · rw [htb] at h'; cases h'
  rw [hsa] at h
  rw [htb] at h'
  exact hab (Option.some.inj (h.trans h'.symm))

/-! ## A binary family of weight vector `1, n − 1, n − 1, 0, …, 0` (Theorem 2.29 of the paper)

`A m` is a tight irreducible partition of `{0,1}^(m+3)`. It is built as in Theorem 2.29 of the
paper, except that the new coordinate is put in front instead of rotating, so that the two
special coordinates are the last two. -/

section Family

/-- `∗…∗1`. -/
def t1 (m : ℕ) : Cube 2 (m + 3) := fun i => if i.val = m + 2 then some 1 else none

/-- `∗…∗00`. -/
def t2 (m : ℕ) : Cube 2 (m + 3) :=
  fun i => if i.val = m + 2 then some 0 else if i.val = m + 1 then some 0 else none

/-- `∗…∗10`. -/
def t3 (m : ℕ) : Cube 2 (m + 3) :=
  fun i => if i.val = m + 2 then some 0 else if i.val = m + 1 then some 1 else none

/-- The partition `{∗…∗1, ∗…∗00, ∗…∗10}`. -/
def T (m : ℕ) : Finset (Cube 2 (m + 3)) := {t1 m, t2 m, t3 m}

/-- `00∗, 100, ∗10, 011, 1∗1` (the partition `A_3` of the paper with the coordinates
reversed). -/
def A0 : Finset (Cube 2 3) :=
  {![some 0, some 0, none],
   ![some 1, some 0, some 0],
   ![none, some 1, some 0],
   ![some 0, some 1, some 1],
   ![some 1, none, some 1]}

/-- The family: `A (m + 1)` glues `A m` and `T m`. -/
def A : (m : ℕ) → Finset (Cube 2 (m + 3))
  | 0 => A0
  | m + 1 => glue (A m) (T m)

theorem t1_succ (m : ℕ) : t1 (m + 1) = cons none (t1 m) := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [t1]
  · simp only [t1, cons_succ, Fin.val_succ]
    split_ifs <;> first | rfl | omega

theorem t2_succ (m : ℕ) : t2 (m + 1) = cons none (t2 m) := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [t2]
  · simp only [t2, cons_succ, Fin.val_succ]
    split_ifs <;> first | rfl | omega

theorem t3_succ (m : ℕ) : t3 (m + 1) = cons none (t3 m) := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [t3]
  · simp only [t3, cons_succ, Fin.val_succ]
    split_ifs <;> first | rfl | omega

theorem T_isPartition (m : ℕ) : IsPartition (T m) := by
  have e2 : ∀ i : Fin (m + 3), i.val = m + 2 → i = ⟨m + 2, by omega⟩ := fun i h => Fin.ext h
  apply isPartition_of
  · intro s hs t ht hst
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact absurd rfl hst
    · exact ⟨⟨m + 2, by omega⟩, 1, 0, by simp [t1], by simp [t2], by decide⟩
    · exact ⟨⟨m + 2, by omega⟩, 1, 0, by simp [t1], by simp [t3], by decide⟩
    · exact ⟨⟨m + 2, by omega⟩, 0, 1, by simp [t2], by simp [t1], by decide⟩
    · exact absurd rfl hst
    · exact ⟨⟨m + 1, by omega⟩, 0, 1, by simp [t2], by simp [t3], by decide⟩
    · exact ⟨⟨m + 2, by omega⟩, 0, 1, by simp [t3], by simp [t1], by decide⟩
    · exact ⟨⟨m + 1, by omega⟩, 1, 0, by simp [t3], by simp [t2], by decide⟩
    · exact absurd rfl hst
  · intro x
    by_cases h1 : x ⟨m + 2, by omega⟩ = 1
    · refine ⟨t1 m, by simp [T], fun i => ?_⟩
      by_cases hi : i.val = m + 2
      · right
        simp [t1, ← h1, e2 i hi]
      · left
        simp [t1, hi]
    · have h0 : x ⟨m + 2, by omega⟩ = 0 := by
        rcases fin_two_cases (x ⟨m + 2, by omega⟩) with h | h
        · exact h
        · exact absurd h h1
      by_cases h2 : x ⟨m + 1, by omega⟩ = 0
      · refine ⟨t2 m, by simp [T], fun i => ?_⟩
        by_cases hi : i.val = m + 2
        · right
          simp [t2, ← h0, e2 i hi]
        · by_cases hi' : i.val = m + 1
          · right
            have : i = ⟨m + 1, by omega⟩ := Fin.ext hi'
            simp [t2, ← h2, this]
          · left
            simp [t2, hi, hi']
      · have h2' : x ⟨m + 1, by omega⟩ = 1 := by
          rcases fin_two_cases (x ⟨m + 1, by omega⟩) with h | h
          · exact absurd h h2
          · exact h
        refine ⟨t3 m, by simp [T], fun i => ?_⟩
        by_cases hi : i.val = m + 2
        · right
          simp [t3, ← h0, e2 i hi]
        · by_cases hi' : i.val = m + 1
          · right
            have : i = ⟨m + 1, by omega⟩ := Fin.ext hi'
            simp [t3, ← h2', this]
          · left
            simp [t3, hi, hi']

/-- No two or more of `∗…∗1, ∗…∗00` have a subcube as their union. -/
theorem pair_not_cube (m : ℕ) (K : Finset (Cube 2 (m + 3))) (hK : K ⊆ {t1 m, t2 m})
    (h1 : 1 < K.card) (c : Cube 2 (m + 3)) : c.pts ≠ ⋃ s ∈ K, s.pts := by
  intro hc
  have hin : ∀ a b, K ⊆ {a, b} → 1 < K.card → a ∈ K := by
    intro a b hab hlt
    by_contra h
    have : K ⊆ {b} := by
      intro s hs
      have := hab hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hs h
      · simp
    have := Finset.card_le_card this
    simp at this
    omega
  have hin1 : t1 m ∈ K := hin _ _ hK h1
  have hin2 : t2 m ∈ K := hin _ _ (by rw [Finset.pair_comm]; exact hK) h1
  have hs1 : (t1 m).pts ⊆ c.pts := by
    intro x hx
    rw [hc]
    exact Set.mem_biUnion hin1 hx
  have hs2 : (t2 m).pts ⊆ c.pts := by
    intro x hx
    rw [hc]
    exact Set.mem_biUnion hin2 hx
  have hcn : ∀ i, c i = none := by
    intro i
    by_cases hi : i.val = m + 2
    · rcases fix_of_subset le_rfl hs1 i with h | h
      · exact h
      · rcases fix_of_subset le_rfl hs2 i with h' | h'
        · exact h'
        · rw [h] at h'
          simp [t1, t2, hi] at h'
    · rcases fix_of_subset le_rfl hs1 i with h | h
      · exact h
      · simpa [t1, hi] using h
  let z : Fin (m + 3) → Fin 2 := fun i => if i.val = m + 1 then 1 else 0
  have hz : z ∈ c.pts := fun i => Or.inl (hcn i)
  rw [hc] at hz
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hz
  have := hK hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · have := hzs ⟨m + 2, by omega⟩
    simp [t1, z] at this
  · have := hzs ⟨m + 1, by omega⟩
    simp [t2, z] at this

theorem A0_isPartition : IsPartition A0 := by
  apply isPartition_of
  · decide
  · decide

theorem A0_irreducible : ¬ Reducible A0 := by
  apply not_reducible_of (le_refl 2) A0_isPartition
  decide

theorem A0_tight : Tight A0 := by
  unfold Tight
  decide

theorem A_spec (m : ℕ) : IsPartition (A m) ∧ ¬ Reducible (A m) ∧ Tight (A m) ∧
    t3 m ∈ A m ∧ t1 m ∉ A m ∧ t2 m ∉ A m := by
  induction m with
  | zero => exact ⟨A0_isPartition, A0_irreducible, A0_tight, by decide, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨hP, hR, hT, h3, h1, h2⟩ := ih
    simp only [A]
    refine ⟨glue_isPartition hP (T_isPartition m),
      glue_irreducible hP (T_isPartition m) hR ⟨t3 m, h3, by simp [T]⟩ ?_,
      glue_tight hT ⟨t1 m, by simp [T], h1⟩, ?_, ?_, ?_⟩
    · intro K hK hK1 c
      refine pair_not_cube m K ?_ hK1 c
      intro s hs
      have := hK hs
      simp only [Finset.mem_sdiff, T, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with ⟨rfl | rfl | rfl, hA⟩
      · simp
      · simp
      · exact absurd h3 hA
    · rw [t3_succ, mem_glue]
      simp [h3, T]
    · rw [t1_succ, mem_glue]
      simp [h1]
    · rw [t2_succ, mem_glue]
      simp [h2]

/-- The size of the expansion of a binary subcube, as a product over the coordinates. -/
def W (q : ℕ) {n : ℕ} (s : Cube 2 n) : ℕ := ∏ i, w q (s i)

theorem W_cons (q : ℕ) {n : ℕ} (a : Option (Fin 2)) (s : Cube 2 n) :
    W q (cons a s) = w q a * W q s := by
  simp [W, Fin.prod_univ_succ]

theorem W_t1 (q m : ℕ) : W q (t1 m) = q - 1 := by
  induction m with
  | zero => simp [W, t1, w, Fin.prod_univ_three]
  | succ m ih => rw [t1_succ, W_cons, ih]; simp [w]

theorem W_t2 (q m : ℕ) : W q (t2 m) = 1 := by
  induction m with
  | zero => simp [W, t2, w, Fin.prod_univ_three]
  | succ m ih => rw [t2_succ, W_cons, ih]; simp [w]

theorem sum_glue (q : ℕ) {n : ℕ} (F0 F1 : Finset (Cube 2 n)) :
    ∑ g ∈ glue F0 F1, W q g = ∑ s ∈ F0 \ F1, W q s + ∑ s ∈ F1 \ F0, (q - 1) * W q s +
      ∑ s ∈ F0 ∩ F1, W q s := by
  have d1 : Disjoint ((F0 \ F1).image (cons (some 0))) ((F1 \ F0).image (cons (some 1))) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨s', -, h⟩ := Finset.mem_image.1 h2
    have := congrFun h 0
    simp at this
  have d2 : Disjoint ((F0 \ F1).image (cons (some 0)) ∪ (F1 \ F0).image (cons (some 1)))
      ((F0 ∩ F1).image (cons none)) := by
    rw [Finset.disjoint_union_left]
    constructor <;>
    · rw [Finset.disjoint_left]
      intro g h1 h2
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨s', -, h⟩ := Finset.mem_image.1 h2
      have := congrFun h 0
      simp at this
  rw [glue, Finset.sum_union d2, Finset.sum_union d1,
    Finset.sum_image (by intro x _ y _ h; exact cons_injective _ h),
    Finset.sum_image (by intro x _ y _ h; exact cons_injective _ h),
    Finset.sum_image (by intro x _ y _ h; exact cons_injective _ h)]
  simp [W_cons, w]

theorem A_weight (q : ℕ) (hq : 1 ≤ q) (m : ℕ) :
    ∑ s ∈ A m, W q s = (m + 2) * q * (q - 1) + 1 := by
  induction m with
  | zero =>
    rw [show A 0 = A0 from rfl, A0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [W, w, Fin.prod_univ_succ]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  | succ m ih =>
    obtain ⟨-, -, -, h3, h1, h2⟩ := A_spec m
    have hTA : T m \ A m = {t1 m, t2 m} := by
      ext s
      simp only [Finset.mem_sdiff, T, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hA⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h3 hA
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h1⟩
        · exact ⟨Or.inr (Or.inl rfl), h2⟩
    have hne : t1 m ≠ t2 m := by
      intro h
      have := congrFun h ⟨m + 2, by omega⟩
      simp [t1, t2] at this
    have hsplit : ∑ s ∈ A m \ T m, W q s + ∑ s ∈ A m ∩ T m, W q s = ∑ s ∈ A m, W q s := by
      rw [← Finset.sdiff_inter_self_left (A m) (T m)]
      exact Finset.sum_sdiff Finset.inter_subset_left
    rw [show A (m + 1) = glue (A m) (T m) from rfl, sum_glue, hTA,
      Finset.sum_pair hne, W_t1, W_t2]
    have : ∑ s ∈ A m \ T m, W q s + ((q - 1) * (q - 1) + (q - 1) * 1) +
        ∑ s ∈ A m ∩ T m, W q s = ∑ s ∈ A m, W q s + ((q - 1) * (q - 1) + (q - 1) * 1) := by
      rw [← hsplit]
      ring
    rw [this, ih]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

end Family

/-! ## Main results -/

/-- The upper bound for every `n ≥ 3` (Theorem 3.3 of the paper): for every `q ≥ 2` there is a
tight irreducible subcube partition of `{0,…,q−1}^n` with exactly `(n − 1)q(q − 1) + 1`
parts. -/
theorem upper_bound_general (n q : ℕ) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    ∃ F : Finset (Subcube.Cube q n), Subcube.IsPartition F ∧ ¬ Subcube.Reducible F ∧
      Subcube.Tight F ∧ F.card = (n - 1) * q * (q - 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨hP, hR, hT, -⟩ := A_spec m
  obtain ⟨h1, h2, h3, h4⟩ := expand_spec hq hP hR hT
  refine ⟨expand q (A m), h1, h2, h3, ?_⟩
  rw [h4, show m + 3 - 1 = m + 2 by omega]
  exact A_weight q (by omega) m

/-- The upper bound for `n = 4`: for every `q ≥ 2` there is a tight irreducible subcube
partition of `{0,…,q−1}^4` with exactly `3q(q − 1) + 1` parts. -/
theorem upper_bound (q : ℕ) (hq : 2 ≤ q) : ∃ F : Finset (Subcube.Cube q 4),
    Subcube.IsPartition F ∧ ¬ Subcube.Reducible F ∧ Subcube.Tight F ∧
      F.card = 3 * q * (q - 1) + 1 :=
  upper_bound_general 4 q (by norm_num) hq

end SubcubeFour.Upper

#print axioms SubcubeFour.Upper.expand_spec
#print axioms SubcubeFour.Upper.upper_bound_general
#print axioms SubcubeFour.Upper.upper_bound

/-! ## The exact minimum

Combining the lower bound `APos` with the upper bound `SubcubeFour.Upper.upper_bound`. -/

/-- Conjecture 4 of the paper for `n = 4`: for every `q ≥ 2`, the minimal size of a tight
irreducible subcube partition of `{0,…,q−1}^4` is exactly `3q(q − 1) + 1`. -/
theorem min_size_eq (q : ℕ) (hq : 2 ≤ q) :
    IsLeast {m | ∃ F : Finset (Subcube.Cube q 4), Subcube.IsPartition F ∧
      ¬ Subcube.Reducible F ∧ Subcube.Tight F ∧ F.card = m} (3 * q * (q - 1) + 1) := by
  refine ⟨SubcubeFour.Upper.upper_bound q hq, ?_⟩
  rintro m ⟨F, hP, hR, hT, rfl⟩
  exact APos q hq F hP hR hT

#print axioms min_size_eq
