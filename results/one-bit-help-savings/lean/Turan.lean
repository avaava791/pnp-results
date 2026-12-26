import Std

namespace GateTuran
open List

theorem pick_min {V : Type} (xs : List V) (ne : xs ≠ []) (f : V → Nat) :
    ∃ i ∈ xs, ∀ j ∈ xs, f i ≤ f j := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs; exact ⟨x,by simp,by simp⟩
    obtain ⟨i,hi,best⟩ := ih empty
    by_cases h : f x ≤ f i
    · refine ⟨x,by simp,?_⟩
      intro j hj
      rcases mem_cons.mp hj with rfl | hj
      · exact Nat.le_refl _
      · exact Nat.le_trans h (best j hj)
    · refine ⟨i,mem_cons_of_mem _ hi,?_⟩
      intro j hj
      rcases mem_cons.mp hj with rfl | hj
      · omega
      · exact best j hj

theorem sum_min {V : Type} (xs : List V) (f : V → Nat) (d : Nat)
    (h : ∀ x ∈ xs, d ≤ f x) : xs.length * d ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    rw [length_cons,Nat.succ_mul,map_cons,sum_cons]
    omega

theorem sum_mono {V : Type} (xs : List V) (f g : V → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [map_cons,map_cons,sum_cons,sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Integer convexity. The slack is (d-q)(d-q+1). -/
theorem quadratic (d q : Nat) : 2*q*(d+1) ≤ (d+1)*d + q*(q+1) := by
  by_cases h : q ≤ d
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,
      Nat.mul_comm r q]
    omega
  · have le : d+1 ≤ q := by omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,
      Nat.mul_comm r d]
    omega

/-- Directed Turán bound. Choose a vertex of minimum outdegree d,
    delete it together with all its outneighbors, and charge the
    outgoing edges of these d+1 vertices. Every allowed ordering on
    the remainder extends by prepending the chosen vertex. -/
theorem edges {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (xs : List V) (nd : xs.Nodup) (loopless : ∀ i, ¬ R i i) (b q : Nat)
    (ord : ∀ s : List V, s ⊆ xs → s.Nodup →
      s.Pairwise (fun i j => ¬ R i j) → s.length ≤ b) :
    2*q*xs.length ≤
      (xs.map (fun i => (xs.filter (fun j => decide (R i j))).length)).sum + b*q*(q+1) := by
  induction b generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons i xs =>
      have one := ord [i] (by simp) (by simp) (by simp)
      simp at one
  | succ b ih =>
    by_cases empty : xs = []
    · simp [empty]
    let deg (i : V) := (xs.filter (fun j => decide (R i j))).length
    obtain ⟨i,hi,best⟩ := pick_min xs empty deg
    let out := (xs.erase i).filter (fun j => decide (R i j))
    let rest := (xs.erase i).filter (fun j => !(decide (R i j)))
    have perm : xs.Perm ((i :: out) ++ rest) :=
      (perm_cons_erase hi).trans
        ((filter_append_perm (fun j => decide (R i j)) (xs.erase i)).symm.cons i)
    have degree : deg i = out.length := by
      have eq := ((perm_cons_erase hi).filter (fun j => decide (R i j))).length_eq
      rw [filter_cons_of_neg (by simp [loopless i])] at eq
      exact eq
    have sub : rest ⊆ xs := fun _ hj =>
      List.mem_of_mem_erase (List.mem_filter.mp hj).1
    have nd' : rest.Nodup := (nd.erase i).filter _
    have smaller : ∀ s : List V, s ⊆ rest → s.Nodup →
        s.Pairwise (fun i j => ¬ R i j) → s.length ≤ b := by
      intro s hs ns pair
      have ni : i ∉ s := by
        intro mem
        exact (nd.mem_erase_iff.mp (mem_filter.mp (hs mem)).1).1 rfl
      have no : ∀ j ∈ s, ¬ R i j := by
        intro j hj
        simpa using (mem_filter.mp (hs hj)).2
      exact Nat.succ_le_succ_iff.mp (ord (i :: s)
        (cons_subset.mpr ⟨hi,fun _ hj => sub (hs hj)⟩)
        (nodup_cons.mpr ⟨ni,ns⟩) (pairwise_cons.mpr ⟨no,pair⟩))
    let deg' (v : V) := (rest.filter (fun j => decide (R v j))).length
    have recBound : 2*q*rest.length ≤ (rest.map deg').sum + b*q*(q+1) :=
      ih rest nd' smaller
    have live : (rest.map deg').sum ≤ (rest.map deg).sum := by
      apply sum_mono
      intro v _
      apply List.Nodup.length_le_of_subset (nd'.filter _)
      intro u hu
      obtain ⟨mem,ok⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨sub mem,ok⟩
    have gone : (out.length+1)*out.length ≤ ((i :: out).map deg).sum := by
      apply sum_min (i :: out)
      intro j hj
      rw [← degree]
      exact best j (perm.symm.subset (mem_append_left _ hj))
    have arith := quadratic out.length q
    change 2*q*xs.length ≤ (xs.map deg).sum + (b+1)*q*(q+1)
    rw [perm.length_eq,length_append,length_cons,(perm.map deg).sum_nat,
      map_append,sum_append,Nat.mul_add (2*q) (out.length+1) rest.length,
      Nat.succ_mul b q,Nat.add_mul (b*q) q (q+1)]
    omega

end GateTuran
