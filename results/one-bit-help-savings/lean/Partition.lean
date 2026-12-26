import Turan

namespace GatePartition
open List

/-- Repeatedly remove a minimum-indegree vertex together with all of its
    current in-neighbors. Each block has size at most one plus the original
    indegree of every vertex in that block. -/
theorem groups {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (xs : List V) (nd : xs.Nodup) (loopless : ∀ i, ¬ R i i)
    (b : Nat) (ord : ∀ s : List V, s ⊆ xs → s.Nodup →
      s.Pairwise (fun i j => ¬ R i j) → s.length ≤ b) :
    ∃ parts : List (List V), parts.flatten.Perm xs ∧ parts.length ≤ b ∧
      (∀ g ∈ parts, g ≠ []) ∧ ∀ g ∈ parts, ∀ i ∈ g,
        g.length - 1 ≤ (xs.filter (fun j => decide (R j i))).length := by
  induction b generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],by simp⟩
    | cons i xs =>
      have one := ord [i] (by simp) (by simp) (by simp)
      simp at one
  | succ b ih =>
    by_cases empty : xs = []
    · subst xs; exact ⟨[],by simp⟩
    let deg (i : V) := (xs.filter (fun j => decide (R j i))).length
    obtain ⟨i,hi,best⟩ := GateTuran.pick_min xs empty deg
    let incoming := (xs.erase i).filter (fun j => decide (R j i))
    let rest := (xs.erase i).filter (fun j => !(decide (R j i)))
    have perm : xs.Perm ((i :: incoming) ++ rest) :=
      (perm_cons_erase hi).trans
        ((filter_append_perm (fun j => decide (R j i)) (xs.erase i)).symm.cons i)
    have degree : deg i = incoming.length := by
      have eq := ((perm_cons_erase hi).filter (fun j => decide (R j i))).length_eq
      rw [filter_cons_of_neg (by simp [loopless i])] at eq
      exact eq
    have sub : rest ⊆ xs := fun _ hj =>
      List.mem_of_mem_erase (List.mem_filter.mp hj).1
    have nd' : rest.Nodup := (nd.erase i).filter _
    have smaller : ∀ s : List V, s ⊆ rest → s.Nodup →
        s.Pairwise (fun i j => ¬ R i j) → s.length ≤ b := by
      intro s hs ns pair
      have ni : ∀ j ∈ s, j ≠ i := fun j hj =>
        (nd.mem_erase_iff.mp (mem_filter.mp (hs hj)).1).1
      have no : ∀ j ∈ s, ¬ R j i := by
        intro j hj
        simpa using (mem_filter.mp (hs hj)).2
      have within : s ++ [i] ⊆ xs := by
        apply append_subset.mpr
        exact ⟨fun _ hu => sub (hs hu),by simp [hi]⟩
      have distinct : (s ++ [i]).Nodup := by
        refine nodup_append.mpr ⟨ns,by simp,?_⟩
        intro j hj k hk
        rw [mem_singleton.mp hk]
        exact ni j hj
      have good : (s ++ [i]).Pairwise (fun u v => ¬ R u v) := by
        refine pairwise_append.mpr ⟨pair,by simp,?_⟩
        intro j hj k hk
        rw [mem_singleton.mp hk]
        exact no j hj
      have h := ord _ within distinct good
      simpa using h
    obtain ⟨parts,p,len,nonempty,lower⟩ := ih rest nd' smaller
    refine ⟨(i :: incoming) :: parts,?_,?_,?_,?_⟩
    · rw [flatten_cons]
      exact (p.append_left _).trans perm.symm
    · simpa using len
    · rw [forall_mem_cons]
      exact ⟨by simp,nonempty⟩
    · intro g hg j hj
      rcases mem_cons.mp hg with rfl | hm
      · rw [length_cons,Nat.add_sub_cancel,← degree]
        exact best j (perm.symm.subset (mem_append_left _ hj))
      · apply Nat.le_trans (lower g hm j hj)
        apply List.Nodup.length_le_of_subset (nd'.filter _)
        intro u hu
        obtain ⟨mem,ok⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨sub mem,ok⟩

def price {V : Type} (w : V → Nat) (parts : List (List V)) :=
  (parts.map (fun g => (g.length-1) * (g.map w).sum)).sum

theorem block_price {V : Type} (w d : V → Nat) (g : List V) (r : Nat)
    (le : ∀ i ∈ g, r ≤ d i) :
    r * (g.map w).sum ≤ (g.map (fun i => w i * d i)).sum := by
  induction g with
  | nil => simp
  | cons i g ih =>
    rw [map_cons,map_cons,sum_cons,sum_cons,Nat.mul_add,Nat.mul_comm r (w i)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le i (by simp)))
      (ih (fun j hj => le j (by simp [hj])))

theorem sum_price {V : Type} (w d : V → Nat) (parts : List (List V))
    (le : ∀ g ∈ parts, ∀ i ∈ g, g.length - 1 ≤ d i) :
    price w parts ≤ (parts.flatten.map (fun i => w i * d i)).sum := by
  induction parts with
  | nil => simp [price]
  | cons g parts ih =>
    rw [flatten_cons,map_append,sum_append]
    exact Nat.add_le_add (block_price w d g _ (le g (by simp)))
      (ih (fun t ht => le t (by simp [ht])))

/-- The partition is independent of the weights. -/
theorem weighted_all {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (xs : List V) (nd : xs.Nodup) (loopless : ∀ i, ¬ R i i)
    (b : Nat) (ord : ∀ s : List V, s ⊆ xs → s.Nodup →
      s.Pairwise (fun i j => ¬ R i j) → s.length ≤ b) :
    ∃ parts : List (List V), parts.flatten.Perm xs ∧ parts.length ≤ b ∧
      (∀ g ∈ parts, g ≠ []) ∧ ∀ w : V → Nat,
        price w parts ≤ (xs.map (fun i => w i * (xs.filter (fun j => decide (R j i))).length)).sum := by
  obtain ⟨parts,p,len,nonempty,lower⟩ := groups R xs nd loopless b ord
  refine ⟨parts,p,len,nonempty,fun w => ?_⟩
  rw [← (p.map _).sum_nat]
  exact sum_price w _ parts lower

theorem weighted {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (xs : List V) (nd : xs.Nodup) (loopless : ∀ i, ¬ R i i)
    (b : Nat) (ord : ∀ s : List V, s ⊆ xs → s.Nodup →
      s.Pairwise (fun i j => ¬ R i j) → s.length ≤ b) (w : V → Nat) :
    ∃ parts : List (List V), parts.flatten.Perm xs ∧ parts.length ≤ b ∧
      (∀ g ∈ parts, g ≠ []) ∧
      price w parts ≤ (xs.map (fun i => w i * (xs.filter (fun j => decide (R j i))).length)).sum := by
  obtain ⟨parts,p,len,nonempty,all⟩ := weighted_all R xs nd loopless b ord
  exact ⟨parts,p,len,nonempty,all w⟩

end GatePartition
