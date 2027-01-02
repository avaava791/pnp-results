module
public import Raw
@[expose] public section

namespace DAG.Raw
open LocalTree LocalTree.Tree
open scoped Classical
noncomputable section

variable (G : Raw)

/-- Vertices reached by following zero or more predecessor edges from the output. -/
inductive Ancestor : Nat → Prop
  | output : Ancestor G.out
  | prev {i j : Nat} : Ancestor i → j ∈ G.pred i → Ancestor j

def kept := G.nodes.filter G.Ancestor

theorem keep_out : G.out ∈ G.kept :=
  Finset.mem_filter.mpr ⟨G.inside.mpr le_rfl,.output⟩

theorem keep_pred {i u : Nat} (hi : i ∈ G.kept) (hu : u ∈ G.pred i) : u ∈ G.kept := by
  obtain ⟨h,a⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr
    ⟨G.inside.mpr ((G.earlier i u hu).le.trans (G.inside.mp h)),.prev a hu⟩

theorem ancestor_inside {i : Nat} (h : G.Ancestor i) : i ∈ G.kept := by
  induction h with
  | output => exact G.keep_out
  | prev _ hu ih => exact G.keep_pred ih hu

/-- Zero-based rank among surviving vertices, in the original topological order. -/
def idx (i : Nat) := (G.kept.filter (· < i)).card

theorem idx_lt {i j : Nat} (hi : i ∈ G.kept) (lt : i < j) : G.idx i < G.idx j := by
  apply Finset.card_lt_card
  have sub : G.kept.filter (· < i) ⊆ G.kept.filter (· < j) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a,b.trans lt⟩
  exact (Finset.ssubset_iff_of_subset sub).mpr
    ⟨i,Finset.mem_filter.mpr ⟨hi,lt⟩,by simp⟩

theorem idx_inj : Set.InjOn G.idx (↑G.kept : Set Nat) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact ((G.idx_lt hi h).ne e).elim
  · exact h
  · exact ((G.idx_lt hj h).ne e.symm).elim

theorem idx_le {i : Nat} (hi : i ∈ G.kept) : G.idx i ≤ G.idx G.out := by
  rcases (G.inside.mp (Finset.mem_filter.mp hi).1).eq_or_lt with h|h
  · rw [h]
  · exact (G.idx_lt hi h).le

theorem idx_all : G.kept.image G.idx = Finset.range (G.idx G.out + 1) := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (G.idx_le hj))
  · rw [Finset.card_range,Finset.card_image_iff.mpr G.idx_inj]
    apply Nat.succ_le_of_lt
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨G.out,G.keep_out,by simp⟩

theorem idx_surj {i : Nat} (hi : i ≤ G.idx G.out) : ∃ u ∈ G.kept, G.idx u = i := by
  apply Finset.mem_image.mp
  rw [idx_all]
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)

def decode (i : Nat) :=
  if hi : i ≤ G.idx G.out then (G.idx_surj hi).choose else G.out

theorem idx_decode {i : Nat} (hi : i ≤ G.idx G.out) :
    G.decode i ∈ G.kept ∧ G.idx (G.decode i) = i := by
  unfold decode
  rw [dite_eq_left hi]
  exact (G.idx_surj hi).choose_spec

theorem decode_idx {u : Nat} (hu : u ∈ G.kept) : G.decode (G.idx u) = u := by
  obtain ⟨a,b⟩ := G.idx_decode (G.idx_le hu)
  exact G.idx_inj a hu b

def compactPred (i : Nat) :=
  if i ≤ G.idx G.out then (G.pred (G.decode i)).image G.idx else ∅

theorem compactPred_eq {i : Nat} (hi : i ∈ G.kept) :
    G.compactPred (G.idx i) = (G.pred i).image G.idx := by
  rw [compactPred,ite_eq_left (G.idx_le hi),G.decode_idx hi]

def compact : Graph where
  out := G.idx G.out
  pred := G.compactPred
  isAnd := fun i => G.isAnd (G.decode i)
  earlier := by
    intro i j hj
    by_cases h : i ≤ G.idx G.out
    · obtain ⟨u,hu,rfl⟩ := G.idx_surj h
      rw [G.compactPred_eq hu] at hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      exact G.idx_lt (G.keep_pred hu hx) (G.earlier _ _ hx)
    · simp [compactPred,h] at hj
  live := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := G.idx_surj hj.le
    have a := (Finset.mem_filter.mp hx).2
    cases a with
    | output => exact (lt_irrefl _ hj).elim
    | @prev u _ h hu =>
      have live := G.ancestor_inside h
      refine ⟨G.idx u,G.idx_le live,?_⟩
      rw [G.compactPred_eq live]
      exact Finset.mem_image_of_mem _ hu

theorem compact_pred {i : Nat} (hi : i ∈ G.kept) :
    G.compact.pred (G.idx i) = (G.pred i).image G.idx :=
  G.compactPred_eq hi

theorem compact_nodes : G.compact.nodes = G.kept.image G.idx := G.idx_all.symm

theorem decode_mem {i : Nat} (h : i ∈ G.compact.nodes) :
    G.decode i ∈ G.kept ∧ G.idx (G.decode i) = i :=
  G.idx_decode (G.compact.inside.mp h)

theorem decode_inj : Set.InjOn G.decode (↑G.compact.nodes : Set Nat) := by
  intro i hi j hj e
  exact (G.decode_mem hi).2.symm.trans
    ((congrArg G.idx e).trans (G.decode_mem hj).2)

theorem degree_le {u : Nat} (hu : u ∈ G.kept) :
    G.compact.degree (G.idx u) ≤ G.degree u := by
  apply Finset.card_le_card_of_injOn G.decode
  · intro j hj
    obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
    rw [G.compact_nodes] at hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [G.compact_pred hi] at he
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp he
    have xu := G.idx_inj (G.keep_pred hi hx) hu e
    rw [G.decode_idx hi]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,xu ▸ hx⟩
  · intro i hi j hj
    exact G.decode_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1

theorem shared_le : G.compact.shared.card ≤ G.shared.card := by
  apply Finset.card_le_card_of_injOn G.decode
  · intro j hj
    obtain ⟨hj,d⟩ := Finset.mem_filter.mp hj
    rw [G.compact_nodes] at hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [G.decode_idx hi]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,d.trans (G.degree_le hi)⟩
  · intro i hi j hj
    exact G.decode_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1

/-- Equality of evaluations depends only on agreement at retained inputs. -/
theorem compact_run (x y : Reading)
    (eq : ∀ u ∈ G.kept, G.pred u = ∅ → x (G.idx u) = y u)
    (i : Nat) (hi : i ∈ G.kept) :
    G.compact.run x (G.idx i) = G.run y i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [Bool.eq_iff_iff,G.compact.run_eq,G.run_eq]
    have op : G.compact.isAnd (G.idx i) = G.isAnd i :=
      congrArg G.isAnd (G.decode_idx hi)
    unfold Graph.gate gate
    rw [G.compact_pred hi,op]
    by_cases leaf : G.pred i = ∅
    · simp [leaf,eq i hi leaf]
    have notLeaf : (G.pred i).image G.idx ≠ ∅ := mt Finset.image_eq_empty.mp leaf
    rw [ite_eq_right leaf,ite_eq_right notLeaf]
    have prev (j) (h : j ∈ G.pred i) := ih j (G.earlier i j h) (G.keep_pred hi h)
    split
    · constructor
      · intro h j hj
        rw [← prev j hj]
        exact h _ (Finset.mem_image_of_mem _ hj)
      · intro h k hk
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
        rw [prev j hj]
        exact h j hj
    · constructor
      · rintro ⟨k,hk,t⟩
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
        exact ⟨j,hj,(prev j hj).symm.trans t⟩
      · rintro ⟨j,hj,t⟩
        exact ⟨_,Finset.mem_image_of_mem G.idx hj,(prev j hj).trans t⟩

/-- Outside the output cone, use false for packing and true for deletion. -/
def extend (b : Bool) (x : Reading) : Reading :=
  fun i => if i ∈ G.kept then x (G.idx i) else b

theorem extend_out (b : Bool) (x : Reading) :
    G.compact.run x G.compact.out = G.run (G.extend b x) G.out :=
  G.compact_run x _ (fun _ hu _ => by simp [extend,hu]) _ G.keep_out

theorem restrict_out (y : Reading) :
    G.compact.run (y ∘ G.decode) G.compact.out = G.run y G.out :=
  G.compact_run (y ∘ G.decode) y (fun _ hu _ => congrArg y (G.decode_idx hu)) _ G.keep_out

theorem compact_packed (p : Nat) : G.compact.Packed p ↔ G.Packed p := by
  constructor
  · rintro ⟨x,out,sep⟩
    refine ⟨fun i => G.extend false (x i),fun i => (G.extend_out false _).symm.trans (out i),?_⟩
    intro i j ne u _ leaf
    by_cases hu : u ∈ G.kept
    · simp only [extend,ite_eq_left hu]
      have m : G.idx u ∈ G.compact.nodes := by
        rw [G.compact_nodes]
        exact Finset.mem_image_of_mem _ hu
      exact sep i j ne _ m (by rw [G.compact_pred hu,Finset.image_eq_empty];exact leaf)
    · simp [extend,hu]
  · rintro ⟨y,out,sep⟩
    refine ⟨fun i => y i ∘ G.decode,fun i => (G.restrict_out _).trans (out i),?_⟩
    intro i j ne k hk leaf
    rw [G.compact_nodes] at hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    rw [G.compact_pred hu,Finset.image_eq_empty] at leaf
    simp only [Function.comp_apply,G.decode_idx hu]
    exact sep i j ne _ (Finset.mem_filter.mp hu).1 leaf

theorem compact_cost (x y : Reading)
    (eq : ∀ u ∈ G.kept, G.pred u = ∅ → x (G.idx u) = y u) :
    (∑ i ∈ G.compact.nodes, if G.compact.pred i = ∅ then leafDebt (x i) else 0) =
    ∑ u ∈ G.kept, if G.pred u = ∅ then leafDebt (y u) else 0 := by
  rw [G.compact_nodes,Finset.sum_image G.idx_inj]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [G.compact_pred hu,Finset.image_eq_empty]
  split
  · exact congrArg leafDebt (eq u hu (by assumption))
  · rfl

theorem compact_stop (b : Nat) : G.compact.Stop b ↔ G.Stop b := by
  have sub : G.kept ⊆ G.nodes := Finset.filter_subset _ _
  constructor
  · rintro ⟨x,out,cost⟩
    refine ⟨G.extend true x,(G.extend_out true x).symm.trans out,?_⟩
    rw [G.compact_cost x (G.extend true x) (fun _ hu _ => by simp [extend,hu])] at cost
    refine le_trans (le_of_eq (Finset.sum_subset sub ?_).symm) cost
    intro i _ hi
    simp [extend,hi,leafDebt]
  · rintro ⟨y,out,cost⟩
    refine ⟨y ∘ G.decode,(G.restrict_out y).trans out,?_⟩
    rw [G.compact_cost (y ∘ G.decode) y (fun _ hu _ => congrArg y (G.decode_idx hu))]
    have h := Finset.sum_sdiff
      (f := fun i => if G.pred i = ∅ then leafDebt (y i) else 0) sub
    exact le_trans (Nat.le_add_left _ _) (h.le.trans cost)

/-- Remove vertices outside the output cone and relabel in topological order. -/
theorem prune : ∃ H : Graph, H.shared.card ≤ G.shared.card ∧
    (∀ p, H.Packed p ↔ G.Packed p) ∧ (∀ b, H.Stop b ↔ G.Stop b) :=
  ⟨G.compact,G.shared_le,G.compact_packed,G.compact_stop⟩

end
end DAG.Raw

#print axioms DAG.Raw.idx_all
#print axioms DAG.Raw.compact
#print axioms DAG.Raw.shared_le
#print axioms DAG.Raw.compact_run
#print axioms DAG.Raw.compact_packed
#print axioms DAG.Raw.compact_cost
#print axioms DAG.Raw.compact_stop
#print axioms DAG.Raw.prune
