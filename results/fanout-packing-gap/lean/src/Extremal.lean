module
public import Maximum
@[expose] public section
open Enumeration LocalTree Tree
open scoped Classical
noncomputable section
namespace DAG.Graph
variable (G : Graph) {r : Nat}

/-- Equality is tested by one inequality per switch mask. -/
theorem extremal_iff (yes : G.Packed r) (no : ¬G.Packed (r+1)) :
    G.Exact (M G.shared.card r) ↔
    ∀ A ⊆ G.shared, M G.shared.card r ≤ G.charge (M G.shared.card r) A := by
  constructor
  · intro h A ha
    by_contra! bad
    exact h.2 _ bad ((G.cut_iff bad).mpr ⟨A,ha,le_rfl⟩)
  · intro h
    refine ⟨G.finite_upper yes no,?_⟩
    intro n lt hn
    obtain ⟨A,ha,d⟩ := (G.cut_iff lt).mp hn
    exact lt.not_ge ((h A ha).trans d)

#print axioms extremal_iff
end DAG.Graph

namespace Enumeration

theorem exactMaximum (k r : Nat) (pos : 0 < r) :
    ∃ T : Grove k, classOf k r T ∧ resistant T (M k r) ∧
      ∃ (x : Inputs T) (v : Reading), semantics T x v ∧ v k = false ∧
        (∑ i, (T i).removed (x i)) = M k r := by
  obtain ⟨T,h,lb⟩ := (maximum k r pos).1
  refine ⟨T,h,lb,?_⟩
  by_contra! ne
  have more : resistant T (M k r+1) := by
    intro x v hv off
    have a := lb x v hv off
    have d := ne x v hv off
    omega
  exact Nat.not_succ_le_self _ (universal h more)

#print axioms exactMaximum
end Enumeration
end
