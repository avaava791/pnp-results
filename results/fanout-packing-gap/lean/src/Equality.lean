module
public import Attach
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace DAG.Graph
open LocalTree.Tree
open scoped Classical
noncomputable section
variable (G : Graph)

/-- The only free bits are the k shared vertices. The output is off. -/
def mask (A : Finset Nat) : Reading := fun j => decide (j ∈ A)
def charge (cap : Nat) (A : Finset Nat) :=
  ∑ j ∈ G.roots, G.due cap (mask A) j

theorem cut_iff {cap n : Nat} (lt : n < cap) :
    G.Stop n ↔ ∃ A ⊆ G.shared, G.charge cap A ≤ n := by
  have fresh : G.out ∉ G.shared := by
    intro h
    have eq := G.root_count
    rw [roots, Finset.insert_eq_of_mem h] at eq
    omega
  constructor
  · rintro ⟨x,hx,dx⟩
    let A := G.shared.filter (fun i => G.run x i = true)
    have same (j) (hj : j ∈ G.shared) : mask A j = G.run x j := by
      simp [mask,A,hj]
    refine ⟨A,Finset.filter_subset _ _,le_trans ?_ dx⟩
    rw [← G.deletion_count]
    apply Finset.sum_le_sum
    intro j hj
    have eq : mask A j = G.run x j := by
      rcases Finset.mem_insert.mp hj with rfl|h
      · simp [mask,A,fresh,hx]
      exact same _ h
    have fee : G.cost cap (mask A) j = G.cost cap (G.run x) j :=
      Expr.price_eq _ _ (G.tree_safe j) (fun i hi => same i hi.1)
    rw [due,eq,fee]
    split
    · exact Nat.zero_le _
    · apply min_cost
      intro holds
      exact (by assumption : ¬G.run x j = true) ((G.semantics x j).mp holds)
  · rintro ⟨A,sub,h⟩
    have off : mask A G.out = false := by
      simp [mask,show G.out ∉ A from fun h => fresh (sub h)]
    have ok (j) (hj : j ∈ G.roots) : G.No cap (mask A) j := by
      intro f
      have total := G.roots.sum_erase_add (fun i => G.due cap (mask A) i) hj
      unfold charge at h
      have small : G.due cap (mask A) j < cap := by omega
      simpa [due,f] using small
    obtain ⟨x,hx,dx⟩ := G.lift_no cap (mask A) ok off
    exact ⟨x,hx,dx.trans h⟩

def Exact (b : Nat) := G.Stop b ∧ ∀ n < b, ¬G.Stop n

theorem equality (b : Nat) :
    G.Exact b ↔
      (∀ A ⊆ G.shared, b ≤ G.charge (b+1) A) ∧
      (∃ A ⊆ G.shared, G.charge (b+1) A = b) := by
  constructor
  · rintro ⟨ub,lb⟩
    have all (A) (sub : A ⊆ G.shared) : b ≤ G.charge (b+1) A := by
      by_contra! bad
      exact lb _ bad ((G.cut_iff (bad.trans (Nat.lt_succ_self b))).mpr ⟨A,sub,le_rfl⟩)
    obtain ⟨A,sub,h⟩ := (G.cut_iff (Nat.lt_succ_self b)).mp ub
    exact ⟨all,A,sub,le_antisymm h (all A sub)⟩
  · rintro ⟨all,A,sub,h⟩
    refine ⟨(G.cut_iff (Nat.lt_succ_self b)).mpr ⟨A,sub,h.le⟩,?_⟩
    intro n lt hn
    obtain ⟨B,hB,hb⟩ := (G.cut_iff (lt.trans (Nat.lt_succ_self b))).mp hn
    exact lt.not_ge ((all B hB).trans hb)

#print axioms cut_iff
#print axioms equality
end
end DAG.Graph
