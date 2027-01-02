module
public import Strict
@[expose] public section
namespace DAG.Graph
open LocalTree.Tree
open scoped Classical
variable (G : Graph) {p : Nat}

/-- Attach a rank certificate after history replacements, using actual prices. -/
theorem attach {S : Finset Nat} {j x : Nat} (v : Fin p → Reading)
    (splitS : G.shared = insert j S) (later : ∀ k ∈ S, k < j)
    (old : ∀ k ∈ S, G.Yes v k ∧ ∀ i, G.No p (v i) k)
    (absent : ¬G.Packed p) {d : Fin p → Int} {s t : Fin p → Nat}
    (charge : ∀ i, ((∑ k ∈ S, G.due p (v i) k : Nat) : Int) ≤ (x : Int) + d i)
    (fit : Rank.Fits d s t) : G.Stop (x+(p-1)) := by
  apply G.closeLast splitS later old absent
  obtain ⟨hs,ht,h⟩ := fit
  let a := fun i => decide (s i < G.cost p (v i) j)
  refine ⟨a,fun i => p-1-t i,⟨s,hs,fun _ hi => of_decide_eq_true hi⟩,
    Rank.reverse_separate _ ht (fun i => (h i).2.1),?_,?_,?_⟩
  · intro i
    have := i.isLt
    change p-1-t i < p
    omega
  · intro i hi
    simp only [a,decide_eq_false_iff_not] at hi
    exact (Nat.le_of_not_lt hi).trans_lt (h i).1
  · intro i
    have hi := charge i
    obtain ⟨_,small,ineq⟩ := h i
    simp only [Network.pay,a,decide_eq_true_eq]
    split <;> omega

theorem attach16 {S : Finset Nat} {j : Nat} (v : Fin 16 → Reading)
    (splitS : G.shared = insert j S) (later : ∀ k ∈ S, k < j)
    (old : ∀ k ∈ S, G.Yes v k ∧ ∀ i, G.No 16 (v i) k)
    (absent : ¬G.Packed 16) {d : Fin 16 → Int} {s t : Fin 16 → Nat}
    (charge : ∀ i, ((∑ k ∈ S, G.due 16 (v i) k : Nat) : Int) ≤
      ((4*S.card : Nat) : Int) + d i)
    (fit : Rank.Fits d s t) : G.Stop (4*G.shared.card+11) := by
  have fresh : j ∉ S := fun h => (later _ h).false
  have endEq : 4*G.shared.card+11 = 4*S.card+(16-1) := by
    rw [splitS, Finset.card_insert_of_notMem fresh]
    omega
  rw [endEq]
  exact G.attach v splitS later old absent charge fit

#print axioms closeLast
#print axioms attach
#print axioms attach16
end DAG.Graph
