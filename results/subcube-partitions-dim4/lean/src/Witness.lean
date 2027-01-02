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

/-! ## Partitions satisfying the hypotheses (`QPos` is not vacuous; the bound is attained for
q = 2 and q = 3) -/

namespace SubcubeFour.Witness

open Subcube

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

/-! ### q = 2: an example of size 7 = 3·2·1 + 1 -/

/-- Seven subcubes of `{0,1}^4` (`none` = ∗):
`0∗00, 00∗1, ∗010, 0101, ∗11∗, 1∗0∗, 1011`. -/
def F2 : Finset (Cube 2 4) :=
  {![some 0, none, some 0, some 0],
   ![some 0, some 0, none, some 1],
   ![none, some 0, some 1, some 0],
   ![some 0, some 1, some 0, some 1],
   ![none, some 1, some 1, none],
   ![some 1, none, some 0, none],
   ![some 1, some 0, some 1, some 1]}

theorem F2_card : F2.card = 7 := by decide

theorem F2_tight : Tight F2 := by
  unfold Tight
  decide

theorem F2_isPartition : IsPartition F2 := by
  apply isPartition_of
  · decide
  · decide

theorem F2_irreducible : ¬ Reducible F2 := by
  apply not_reducible_of (le_refl 2) F2_isPartition
  decide

theorem witness_two : IsPartition F2 ∧ ¬ Reducible F2 ∧ Tight F2 ∧ F2.card = 7 :=
  ⟨F2_isPartition, F2_irreducible, F2_tight, F2_card⟩

/-! ### q = 3: an example of size 19 = 3·3·2 + 1 -/

/-- Nineteen subcubes of `{0,1,2}^4` (`none` = ∗):
`0000, 0∗∗1, ∗010, 0020, ∗1∗0, 1000, 1020, 200∗, 2011, 202∗, 21∗1, 0∗∗2, 2012, 21∗2,
02∗0, 1∗∗1, 12∗0, 1∗∗2, 22∗∗`. -/
def F3 : Finset (Cube 3 4) :=
  {![some 0, some 0, some 0, some 0],
   ![some 0, none, none, some 1],
   ![none, some 0, some 1, some 0],
   ![some 0, some 0, some 2, some 0],
   ![none, some 1, none, some 0],
   ![some 1, some 0, some 0, some 0],
   ![some 1, some 0, some 2, some 0],
   ![some 2, some 0, some 0, none],
   ![some 2, some 0, some 1, some 1],
   ![some 2, some 0, some 2, none],
   ![some 2, some 1, none, some 1],
   ![some 0, none, none, some 2],
   ![some 2, some 0, some 1, some 2],
   ![some 2, some 1, none, some 2],
   ![some 0, some 2, none, some 0],
   ![some 1, none, none, some 1],
   ![some 1, some 2, none, some 0],
   ![some 1, none, none, some 2],
   ![some 2, some 2, none, none]}

theorem F3_card : F3.card = 19 := by decide

theorem F3_tight : Tight F3 := by
  unfold Tight
  decide

theorem F3_isPartition : IsPartition F3 := by
  apply isPartition_of
  · decide
  · decide

theorem F3_irreducible : ¬ Reducible F3 := by
  apply not_reducible_of (by norm_num) F3_isPartition
  decide +kernel

theorem witness_three : IsPartition F3 ∧ ¬ Reducible F3 ∧ Tight F3 ∧ F3.card = 19 :=
  ⟨F3_isPartition, F3_irreducible, F3_tight, F3_card⟩

end SubcubeFour.Witness

open SubcubeFour.Witness in
theorem QPos_sharp_at_two : ∃ F : Finset (Subcube.Cube 2 4),
    IsPartition F ∧ ¬ Reducible F ∧ Tight F ∧ F.card = 3 * 2 * (2 - 1) + 1 :=
  ⟨F2, F2_isPartition, F2_irreducible, F2_tight, F2_card⟩

open SubcubeFour.Witness in
theorem QPos_sharp_at_three : ∃ F : Finset (Subcube.Cube 3 4),
    IsPartition F ∧ ¬ Reducible F ∧ Tight F ∧ F.card = 3 * 3 * (3 - 1) + 1 :=
  ⟨F3, F3_isPartition, F3_irreducible, F3_tight, F3_card⟩

#print axioms SubcubeFour.Witness.witness_two
#print axioms SubcubeFour.Witness.witness_three
#print axioms QPos_sharp_at_three
#print axioms QPos_sharp_at_two

/-! ### Types of the two examples

Here `(Finset.univ.filter (fun i => s i = none)).card` is the number of free coordinates of `s`
(its dimension), and `F.filter (fun s => ... = d)` is the set of parts of dimension `d`. -/

namespace SubcubeFour.Witness

open Subcube

/-- The example for q = 2 is of star type: both parts of dimension 2 fix coordinate 2.
It has 2 parts of dimension 0 and 2 parts of dimension 2, and `q * a_2 = a_0 + q * (q - 1) ^ 2`. -/
theorem F2_type :
    (∀ s ∈ F2, (Finset.univ.filter (fun i => s i = none)).card = 2 → s 2 ≠ none) ∧
    (F2.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 0)).card = 2 ∧
    (F2.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 2)).card = 2 ∧
    2 * (F2.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 2)).card =
      (F2.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 0)).card +
        2 * (2 - 1) ^ 2 := by
  decide

/-- The example for q = 3 is of triangle type: coordinate 2 is free in all parts of dimension 2,
and every coordinate is free in some part of dimension 2 (so no coordinate is fixed by all of
them). It has 6 parts of dimension 0 and 6 parts of dimension 2, and
`q * a_2 = a_0 + q * (q - 1) ^ 2`. -/
theorem F3_type :
    (∀ s ∈ F3, (Finset.univ.filter (fun i => s i = none)).card = 2 → s 2 = none) ∧
    (∀ c : Fin 4, ∃ s ∈ F3, (Finset.univ.filter (fun i => s i = none)).card = 2 ∧ s c = none) ∧
    (F3.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 0)).card = 6 ∧
    (F3.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 2)).card = 6 ∧
    3 * (F3.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 2)).card =
      (F3.filter (fun s => (Finset.univ.filter (fun i => s i = none)).card = 0)).card +
        3 * (3 - 1) ^ 2 := by
  decide +kernel

end SubcubeFour.Witness

#print axioms SubcubeFour.Witness.F2_type
#print axioms SubcubeFour.Witness.F3_type
