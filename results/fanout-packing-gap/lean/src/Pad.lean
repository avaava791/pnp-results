module
public import Extremal
@[expose] public section

namespace DAG.Graph
open LocalTree LocalTree.Tree
open scoped Classical
noncomputable section

variable (G : Graph)

/-- The old output has two successors, its unary copy and the new OR output. -/
def padPred (i : Nat) : Finset Nat :=
  if i ≤ G.out then G.pred i
  else if i = G.out+1 then {G.out}
  else if i = G.out+2 then {G.out, G.out+1}
  else ∅

def padOne : Graph where
  out := G.out+2
  pred := G.padPred
  isAnd := fun i => if i ≤ G.out then G.isAnd i else false
  earlier := by
    intro i j hj
    unfold padPred at hj
    split at hj
    · exact G.earlier i j hj
    split at hj
    · rw [Finset.mem_singleton] at hj
      omega
    split at hj
    · rw [Finset.mem_insert,Finset.mem_singleton] at hj
      omega
    · exact False.elim (Finset.notMem_empty _ hj)
  live := by
    intro j hj
    by_cases old : j < G.out
    · obtain ⟨i,hi,edge⟩ := G.live j old
      exact ⟨i,by omega,by rw [padPred,ite_eq_left hi]; exact edge⟩
    · refine ⟨G.out+2,le_rfl,?_⟩
      simp only [padPred,ite_eq_right (show ¬G.out+2 ≤ G.out by omega),
        ite_eq_right (show G.out+2 ≠ G.out+1 by omega),ite_true,
        Finset.mem_insert,Finset.mem_singleton]
      omega

theorem padPred_old (i : Nat) (hi : i ≤ G.out) :
    G.padOne.pred i = G.pred i := by
  change G.padPred i = _
  rw [padPred,ite_eq_left hi]

theorem padPred_copy : G.padOne.pred (G.out+1) = {G.out} := by
  change G.padPred (G.out+1) = _
  simp [padPred]

theorem padPred_end : G.padOne.pred (G.out+2) = {G.out,G.out+1} := by
  change G.padPred (G.out+2) = _
  simp [padPred]

theorem pad_sum (f : Nat → Nat) :
    (∑ i ∈ G.padOne.nodes, f i) =
      (∑ i ∈ G.nodes, f i) + f (G.out+1) + f (G.out+2) := by
  change (∑ i ∈ Finset.range (G.out+2+1), f i) =
    (∑ i ∈ Finset.range (G.out+1), f i) + _ + _
  rw [Finset.sum_range_succ,Finset.sum_range_succ]

theorem pad_degree (j : Nat) :
    G.padOne.degree j = G.degree j + (if j = G.out then 1 else 0)
      + (if j = G.out ∨ j = G.out+1 then 1 else 0) := by
  have formula (H : Graph) :
      H.degree j = ∑ i ∈ H.nodes, if j ∈ H.pred i then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [degree]
  rw [formula,formula,G.pad_sum,G.padPred_copy,G.padPred_end]
  simp only [Finset.mem_singleton,Finset.mem_insert]
  have old : (∑ i ∈ G.nodes, if j ∈ G.padOne.pred i then 1 else 0) =
      ∑ i ∈ G.nodes, if j ∈ G.pred i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [G.padPred_old i (G.inside.mp hi)]
  rw [old]

theorem pad_shared : G.padOne.shared = G.roots := by
  ext j
  have old : G.out ≤ j → G.degree j = 0 := by
    intro le
    by_contra ne
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < G.degree j by omega)
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    exact (G.earlier _ _ hj).not_ge ((G.inside.mp hi).trans le)
  simp only [roots,shared,Finset.mem_insert,Finset.mem_filter,inside,pad_degree]
  change (j ≤ G.out+2 ∧ _) ↔ _
  split_ifs <;> omega

theorem pad_run_old (x : Reading) (i : Nat) (hi : i ≤ G.out) :
    G.padOne.run x i = G.run x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have same (j) (hj : j ∈ G.pred i) : G.padOne.run x j = G.run x j :=
      ih j (G.earlier i j hj) ((G.earlier i j hj).le.trans hi)
    have op : G.padOne.isAnd i = G.isAnd i := by
      change (if i ≤ G.out then G.isAnd i else false) = _
      rw [ite_eq_left hi]
    apply Bool.eq_iff_iff.mpr
    rw [run_eq,run_eq,gate,gate,G.padPred_old i hi,op]
    split
    · exact Iff.rfl
    split
    · exact forall_congr' fun j => forall_congr' fun hj => by rw [same j hj]
    · exact exists_congr fun j => and_congr_right fun hj => by rw [same j hj]

theorem pad_run (x : Reading) :
    G.padOne.run x G.padOne.out = G.run x G.out := by
  have copy : G.padOne.run x (G.out+1) = G.run x G.out := by
    apply Bool.eq_iff_iff.mpr
    rw [run_eq,gate,G.padPred_copy]
    simp [G.pad_run_old x G.out le_rfl]
  apply Bool.eq_iff_iff.mpr
  change G.padOne.run x (G.out+2) = true ↔ _
  have op : G.padOne.isAnd (G.out+2) = false := by simp [padOne]
  rw [run_eq,gate,G.padPred_end,op]
  simp [G.pad_run_old x G.out le_rfl,copy]

theorem pad_input (i : Nat) :
    (i ∈ G.padOne.nodes ∧ G.padOne.pred i = ∅) ↔
    (i ∈ G.nodes ∧ G.pred i = ∅) := by
  rw [inside,inside]
  change (i ≤ G.out+2 ∧ _) ↔ _
  by_cases hi : i ≤ G.out
  · rw [G.padPred_old i hi]
    exact and_congr (by omega) Iff.rfl
  by_cases ext : i ≤ G.out+2
  · rcases (show i = G.out+1 ∨ i = G.out+2 by omega) with rfl|rfl <;>
      simp [padPred_copy,padPred_end]
  · simp [hi,ext]

theorem pad_packed (p : Nat) : G.padOne.Packed p ↔ G.Packed p := by
  apply exists_congr
  intro x
  simp only [pad_run]
  apply and_congr_right
  intro _
  constructor
  · intro h i j ne u hu he
    obtain ⟨hu,he⟩ := (G.pad_input u).mpr ⟨hu,he⟩
    exact h i j ne u hu he
  · intro h i j ne u hu he
    obtain ⟨hu,he⟩ := (G.pad_input u).mp ⟨hu,he⟩
    exact h i j ne u hu he

theorem pad_stop (b : Nat) : G.padOne.Stop b ↔ G.Stop b := by
  apply exists_congr
  intro x
  have old :
      (∑ i ∈ G.nodes, if G.padOne.pred i = ∅ then leafDebt (x i) else 0) =
      ∑ i ∈ G.nodes, if G.pred i = ∅ then leafDebt (x i) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [G.padPred_old i (G.inside.mp hi)]
  rw [G.pad_run,G.pad_sum,old,G.padPred_copy,G.padPred_end]
  simp

theorem pad (G : Graph) (k : Nat) (le : G.shared.card ≤ k) :
    ∃ H : Graph, H.shared.card = k ∧ (∀ p, H.Packed p ↔ G.Packed p) ∧
      (∀ b, H.Stop b ↔ G.Stop b) := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨G,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  | succ k _ ih =>
    obtain ⟨H,size,hp,hs⟩ := ih
    exact ⟨H.padOne,by rw [H.pad_shared,H.root_count,size],
      fun p => (H.pad_packed p).trans (hp p),fun b => (H.pad_stop b).trans (hs b)⟩

#print axioms pad_shared
#print axioms pad_run
#print axioms pad_packed
#print axioms pad_stop
#print axioms pad
end
end DAG.Graph
