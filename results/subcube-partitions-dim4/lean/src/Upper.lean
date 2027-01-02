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
