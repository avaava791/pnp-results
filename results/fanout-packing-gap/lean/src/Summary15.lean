module
public import Bootstrap
@[expose] public section
namespace Pairing
open Enumeration

def value15 (k : Nat) : Nat :=
  if k = 0 then 15 else if k % 2 = 0 ∧ k ≤ 6 then 4*k+12 else 4*k+11

theorem zeroShared (r : Nat) (pos : 0 < r) : M 0 r = r := by
  refine le_antisymm ?_ (Enumeration.nonempty 0 r pos)
  obtain ⟨T,⟨ok,_,no⟩,res⟩ := (Enumeration.maximum 0 r pos).1
  simpa [Enumeration.bound] using Enumeration.ceiling (Enumeration.order ok) no res

theorem whole (cert : FrontSeven) (k : Nat) : M k 15 = value15 k := by
  unfold value15
  split
  · subst k; exact zeroShared 15 (by decide)
  split
  · have cases : k = 2 ∨ k = 4 ∨ k = 6 := by omega
    rcases cases with h|h|h <;> subst k
    · exact Triangle.two 15 (by decide)
    · exact smallFifteen.1
    · exact smallFifteen.2
  by_cases even : k%2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+8 := ⟨k/2-4,by omega⟩
    rw [conditional cert]
    omega
  obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
  have h : M (2*m+1) 15 = m*8+15 := Lower.odd_odd m 7
  omega

theorem equality15 (cert : FrontSeven) (G : DAG.Graph)
    (yes : G.Packed 15) (no : ¬G.Packed 16) :
    let b := value15 G.shared.card
    G.Exact b ↔ ∀ A ⊆ G.shared, b ≤ G.charge b A := by
  simpa only [whole cert] using G.extremal_iff yes no

#print axioms zeroShared
#print axioms whole
#print axioms equality15
end Pairing
