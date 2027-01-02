module
public import Six
public import Gap
@[expose] public section
namespace Lower
open Enumeration Families
open scoped Classical

def Region (k r : Nat) := established k r ∨ r = 6

theorem exactRegion (k r : Nat) (pos : 0 < r) (h : Region k r) :
    M k r = candidate k r := by
  rcases h with a|rfl
  · exact resolved _ _ pos a
  · exact Spread.exact6 k

theorem classRegion (G : DAG.Graph) (r : Nat) (pos : 0 < r)
    (h : Region G.shared.card r) :
    (G.Packed r ∧ ¬G.Packed (r+1) ∧ G.Exact (candidate G.shared.card r)) ↔
      ∃ X ∈ atlas G.shared.card r (candidate G.shared.card r),
        ∀ i, ∃ x ∈ X i, Enc G.index i (G.parts i) x := by
  rw [← exactRegion _ _ pos h]
  exact classification G r

theorem obstructionRegion (k r : Nat) (pos : 0 < r) (bad : M k r ≠ candidate k r) :
    4 ≤ k ∧ 7 ≤ r ∧ r ≠ 9 ∧ (k%2=0 ∨ r%2=0) ∧
    candidate k r < M k r ∧ M k r ≤ cap k r ∧
    term k r (candidate k r+1) = 1 := by
  have out : ¬ Region k r := fun h => bad (exactRegion k r pos h)
  have lo := uniform k r pos
  have up := cap_bound k r pos
  unfold Region established at out
  rw [term_iff _ _ _ pos,ite_eq_left (by omega)]
  exact ⟨by omega,by omega,by omega,by omega,by omega,up,rfl⟩

#print axioms exactRegion
#print axioms classRegion
#print axioms obstructionRegion
end Lower
