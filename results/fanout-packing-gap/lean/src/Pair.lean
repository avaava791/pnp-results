module
public import Complete
@[expose] public section
namespace Pairing
open Finset
def Fits (c : Nat → Nat) (A : Finset Nat) :=
  ∀ s, (A.filter (fun i => c i ≤ s)).card ≤ s

theorem seats (c : Nat → Nat) (A : Finset Nat) (ok : Fits c A) :
    ∃ f : Nat → Nat, (∀ i ∈ A, f i < c i ∧ f i < A.card) ∧ Set.InjOn f ↑A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨j,hj,hmax⟩ := A.exists_max_image c ne
      have cap := ok (c j)
      rw [filter_eq_self.mpr hmax] at cap
      have sub := A.erase_ssubset hj
      have cnt := card_erase_add_one hj
      have good : Fits c (A.erase j) := fun s =>
        (card_le_card (filter_subset_filter _ sub.1)).trans (ok s)
      obtain ⟨f,l,d⟩ := ih _ sub good
      refine ⟨fun i => if i = j then (A.erase j).card else f i,?_,?_⟩
      · intro i hi
        by_cases e : i = j
        · subst i; simp only [ite_true]; omega
        · have := l i (mem_erase.mpr ⟨e,hi⟩)
          simp only [ite_eq_right e]; omega
      · intro i hi u hu eq
        by_cases a : i = j <;> by_cases b : u = j
        · exact a.trans b.symm
        · have := l u (mem_erase.mpr ⟨b,hu⟩)
          simp only [a,ite_true,ite_eq_right b] at eq
          omega
        · have := l i (mem_erase.mpr ⟨a,hi⟩)
          simp only [b,ite_true,ite_eq_right a] at eq
          omega
        · exact d (mem_erase.mpr ⟨a,hi⟩) (mem_erase.mpr ⟨b,hu⟩)
            (by simpa [a,b] using eq)
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem choose (c key : Nat → Nat) (A : Finset Nat) :
    ∃ S ⊆ A, Fits c S ∧ ∀ j ∈ A, j ∉ S →
      ∃ U ⊆ S, c j ≤ U.card ∧ ∀ i ∈ U, i ≠ j ∧ key j ≤ key i ∧ c i ≤ U.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨j,hj,hmin⟩ := A.exists_min_image key ne
      obtain ⟨S,sub,fit,lose⟩ := ih _ (A.erase_ssubset hj)
      have ss := sub.trans (erase_subset j A)
      by_cases add : Fits c (insert j S)
      · refine ⟨insert j S,insert_subset hj ss,add,?_⟩
        intro i hi miss
        have h := not_or.mp (mt mem_insert.mpr miss)
        obtain ⟨U,u,b,w⟩ := lose i (mem_erase.mpr ⟨h.1,hi⟩) h.2
        exact ⟨U,u.trans (subset_insert _ _),b,w⟩
      · refine ⟨S,ss,fit,?_⟩
        intro i hi miss
        by_cases same : i=j
        · subst i
          obtain ⟨s,hs⟩ := not_forall.mp add
          rw [filter_insert] at hs
          split at hs
          · next le =>
            have a := card_insert_le j (S.filter (fun i => c i ≤ s))
            have v := fit s
            refine ⟨_,filter_subset (fun i => c i ≤ s) S,by omega,?_⟩
            intro q hq
            obtain ⟨hq,cq⟩ := mem_filter.mp hq
            exact ⟨(mem_erase.mp (sub hq)).1,hmin _ (ss hq),by omega⟩
          · exact (hs (fit s)).elim
        · exact lose i (mem_erase.mpr ⟨same,hi⟩) miss
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,by simp,by simp [Fits],by simp⟩


def bad (h t : Nat) (c : Nat → Nat) (S : Finset Nat) :=
  (range h).filter fun i => h+i < t + (if i ∈ S then 0 else c i)

theorem rightBound (h t : Nat) (c : Nat → Nat) (S : Finset Nat)
    (loss : ∀ j ∈ range h, j ∉ S →
      ∃ U ⊆ S, c j - h ≤ U.card ∧ ∀ i ∈ U, i ≠ j ∧ h-j ≤ h-i ∧ c i - h ≤ U.card) :
    (bad h t c S).card ≤ t := by
  have small := (card_le_card (filter_subset _ _ : bad h t c S ⊆ range h)).trans
    (card_range h).le
  by_cases ht : h ≤ t
  · exact small.trans ht
  by_cases pos : (bad h t c S).Nonempty
  · let j := (bad h t c S).max' pos
    obtain ⟨hj,low⟩ := mem_filter.mp (show j ∈ bad h t c S from max'_mem _ _)
    have miss (i) (hi : i ∈ bad h t c S) : i ∉ S := by
      intro m
      have w := (mem_filter.mp hi).2
      rw [ite_eq_left m] at w
      omega
    obtain ⟨U,sub,cap,prev⟩ := loss j hj (miss j (max'_mem _ _))
    have lt := mem_range.mp hj
    have total : bad h t c S ∪ U ⊆ range (j+1) := by
      intro i hi
      rw [mem_range]
      rcases mem_union.mp hi with b|u
      · exact Nat.lt_succ_of_le (le_max' _ _ b)
      · have := (prev _ u).2.1
        omega
    have dis : Disjoint (bad h t c S) U :=
      disjoint_left.mpr fun i a b => miss i a (sub b)
    have size := card_le_card total
    rw [card_union_of_disjoint dis,card_range] at size
    rw [ite_eq_right (miss j (max'_mem _ _))] at low
    omega
  · simp [not_nonempty_iff_eq_empty.mp pos]

theorem twoRows (h : Nat) (a c : Nat → Nat) (le : ∀ i < h, c i ≤ a i) :
    ∃ L ⊆ range h, ∃ R ⊆ range h, Fits a L ∧ Fits (fun i => c i - h) R ∧
      ∀ t, (bad h t a L).card + (bad h t c R).card ≤ t := by
  obtain ⟨L,l,hl,lose⟩ := choose a id (range h)
  obtain ⟨R,r,hr,fail⟩ := choose (fun i => c i-h) (fun i => h-i) (range h)
  refine ⟨L,l,R,r,hl,hr,?_⟩
  intro t
  let A := bad h t a L
  let B := bad h t c R
  change A.card + B.card ≤ t
  have br : B.card ≤ h := (card_le_card (filter_subset _ _)).trans (card_range h).le
  have bt : B.card ≤ t := rightBound _ _ _ _ fail
  by_cases pos : A.Nonempty
  · let j := A.max' pos
    have sub : A ⊆ range (j+1) := fun _ hi => mem_range.mpr (Nat.lt_succ_of_le
      (le_max' _ _ hi))
    have bound := card_le_card sub
    rw [card_range] at bound
    by_cases cheap : h+j < t
    · omega
    obtain ⟨hj,low⟩ := mem_filter.mp (show j ∈ bad h t a L from max'_mem _ pos)
    have miss : j ∉ L := by
      intro eq
      rw [ite_eq_left eq] at low
      omega
    rw [ite_eq_right miss] at low
    obtain ⟨U,u,cap,after⟩ := lose j hj miss
    have total := card_le_card (show B ∪ U ⊆ range h from
      union_subset (filter_subset _ _) (u.trans l))
    rw [card_range] at total
    have small : B ∩ U ⊆ (range (t+U.card-h)) \ (range (j+1)) := by
      intro i hi
      obtain ⟨ib,iu⟩ := mem_inter.mp hi
      obtain ⟨ne,ge,price⟩ := after _ iu
      change j ≤ i at ge
      obtain ⟨mem,bi⟩ := mem_filter.mp ib
      have ci := le i (mem_range.mp mem)
      simp only [mem_sdiff,mem_range]
      split at bi <;> omega
    have cnt := card_le_card small
    have cut := card_sdiff_add_card_eq_card (show range (j+1) ⊆ range (t+U.card-h)
      from range_mono (by omega))
    rw [card_range, card_range] at cut
    have := card_union_add_card_inter B U
    omega
  · simp [not_nonempty_iff_eq_empty.mp pos,bt]

#print axioms seats
#print axioms choose
#print axioms rightBound
#print axioms twoRows
end Pairing
