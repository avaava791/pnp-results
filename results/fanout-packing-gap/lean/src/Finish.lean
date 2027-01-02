module
public import Join8
public import Minimal
@[expose] public section
namespace Lower
open Enumeration Families
open scoped Classical

theorem settled (k r : Nat) (pos : 0 < r) (h : Region k r ∨ r = 7) :
    M k r = candidate k r := by
  rcases h with known|rfl
  · exact exactRegion k r pos known
  · exact Eight.exact7 k

theorem initial (k r : Nat) (hr : 0 < r) (h : r ≤ 7 ∨ r = 9) :
    M k r = candidate k r := by
  apply settled k r hr
  unfold Region established
  omega

theorem atlasSettled (G : DAG.Graph) (r : Nat) (pos : 0 < r)
    (h : Region G.shared.card r ∨ r = 7) :
    (G.Packed r ∧ ¬G.Packed (r+1) ∧ G.Exact (candidate G.shared.card r)) ↔
      ∃ X ∈ atlas G.shared.card r (candidate G.shared.card r),
        ∀ i, ∃ x ∈ X i, Enc G.index i (G.parts i) x := by
  rw [← settled _ _ pos h]
  exact classification G r

theorem remaining {k r : Nat} (bad : First k r) :
    4 ≤ k ∧ (r = 8 ∨ 10 ≤ r) ∧ (k%2=0 ∨ r%2=0) ∧ M k (r-1)+2 ≤ M k r := by
  have out := obstructionRegion k r bad.1 bad.2.1
  have ne : r ≠ 7 := by
    rintro rfl
    exact bad.2.1 (Eight.exact7 k)
  exact ⟨out.1,by omega,out.2.2.2.1,jump bad⟩

#print axioms settled
#print axioms initial
#print axioms atlasSettled
#print axioms remaining
end Lower
