module
public import Full
@[expose] public section
namespace DAG.Graph
open Upper LocalTree.Tree
open scoped Classical
variable (G : Graph)

theorem single {r : Nat} (absent : ¬G.Packed (r+1)) (one : G.shared.card = 1) :
    G.Stop r := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp one
  let x : Reading := fun _ => false
  let c := G.cost (r+1) x j
  let v := fun i : Fin (r+1) => setBit x j (decide (i.val < c))
  have val (i) : v i j = decide (i.val < c) := by simp [v,setBit]
  have fee (i) : G.cost (r+1) (v i) j = c := G.stable _ _ _ _ le_rfl
  apply G.finish absent v _ (fun i => r-i.val)
  · intro i l h
    change r-i.val = r-l.val at h
    apply Fin.ext
    omega
  · intro i; omega
  · intro i
    rw [hj,Finset.sum_singleton,due,fee,val]
    simp only [decide_eq_true_eq]
    split <;> omega
  · rw [hj]
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    constructor
    · refine ⟨Fin.val,fun _ _ => Fin.ext,fun i hi => ?_⟩
      change v i j = true at hi
      rw [val,decide_eq_true_eq] at hi
      change i.val < G.cost (r+1) (v i) j
      rwa [fee]
    · intro i hi
      rw [val,decide_eq_false_iff_not] at hi
      rw [fee]
      omega

theorem scaledCost {r k : Nat} (hk : 2 ≤ k) :
    k * H (r+1) / (r+1) ≤ k/2 * r := by
  by_cases small : r ≤ 1
  · rcases (show r = 0 ∨ r = 1 by omega) with h|h <;> subst r <;> simp [H]
  have est : 3 * H (r+1) ≤ r * (r+1) := by
    by_cases eq : r = 2
    · subst r; decide
    have big := Nat.mul_le_mul_right (r+1) (show 3*(r+1) ≤ 4*r by omega)
    have sq := (square (r+1)).1
    rw [Nat.mul_assoc,Nat.mul_assoc] at big
    omega
  have h := Nat.mul_le_mul_left k est
  have t := Nat.mul_le_mul_right (r*(r+1)) (show k ≤ 3*(k/2) by omega)
  have w : k * H (r+1) ≤ (k/2*r)*(r+1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k 3, Nat.mul_assoc] at h
    rw [Nat.mul_assoc] at t
    rw [Nat.mul_assoc (k/2)]
    omega
  exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans w) (Nat.succ_pos r)

theorem scaled (r : Nat) (absent : ¬G.Packed (r+1)) :
    G.Stop ((G.shared.card / 2 + 1) * r) := by
  by_cases one : G.shared.card = 1
  · rw [one]; simpa using G.single absent one
  obtain ⟨x,h,d⟩ := G.upper _ absent
  refine ⟨x,h,?_⟩
  by_cases zero : G.shared.card = 0
  · simpa [zero] using d
  have := scaledCost (r:=r) (k:=G.shared.card) (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem intersecting (absent : ¬G.Packed 2) : G.Stop (G.shared.card / 2 + 1) := by
  simpa using G.scaled 1 absent

#print axioms single
#print axioms scaledCost
#print axioms scaled
#print axioms intersecting
end DAG.Graph
