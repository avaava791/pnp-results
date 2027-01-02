module
public import Slots
@[expose] public section
namespace DAG.Graph
open LocalTree LocalTree.Tree
open scoped Classical
noncomputable section
variable (G : Graph)

theorem priceCap (t : Tree) (v : Reading) (cap : Nat) : t.price cap v ≤ cap := by
  induction t with
  | leaf => exact min_le_left _ _
  | tap k => unfold price; split <;> omega
  | both s r hs _ => exact le_trans (min_le_left _ _) hs
  | either s r _ _ => exact min_le_left _ _

def baseline : Reading := fun _ => false

def twoTable (r : Nat) (hr : 1 ≤ r) (x y : Nat) : Two.Table where
  r := r
  a := G.cost (r+1) baseline x
  c := G.cost (r+1) (setBit baseline x false) y
  high := G.cost (r+1) (setBit baseline x true) y
  positive := hr
  acap := priceCap _ _ _
  mono := mono_price _ _ (by
    intro k hi
    simp [setBit,baseline] at hi)
  ycap := priceCap _ _ _

theorem ordered_pair (size : G.shared.card = 2) :
    ∃ x y, x < y ∧ G.shared = {x,y} := by
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp size
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact ⟨x,y,lt,eq⟩
  · exact ⟨y,x,lt,eq.trans (Finset.pair_comm x y)⟩

theorem two_value {r : Nat} (hr : 1 ≤ r) (absent : ¬G.Packed (r+1))
    {x y : Nat} (lt : x < y) (eq : G.shared = {x,y}) :
    G.Stop (G.twoTable r hr x y).value := by
  let T := G.twoTable r hr x y
  let v := fun i : Fin (r+1) =>
    setBit (setBit baseline x (T.flagX i)) y (T.flagY i)
  have vx (i) : v i x = T.flagX i := by simp [v,setBit,lt.ne]
  have vy (i) : v i y = T.flagY i := by simp [v,setBit]
  have cx (i) : G.cost (r+1) (v i) x = T.a := by
    unfold v
    rw [G.stable _ _ _ _ lt.le,G.stable _ _ _ _ le_rfl]
    rfl
  have cy (i) : G.cost (r+1) (v i) y = T.py i := by
    unfold v Two.Table.py
    rw [G.stable _ _ _ _ le_rfl]
    cases T.flagX i <;> rfl
  apply G.finish absent v _ T.rank T.separate T.in_range
  · intro i
    rw [eq,Finset.sum_pair lt.ne,due,due,vx,vy,cx,cy]
    exact T.invoice i
  · intro j hj
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · unfold Yes No
      simp_rw [vx,cx]
      exact ⟨T.assignedX,T.offX⟩
    · unfold Yes No
      simp_rw [vy,cy]
      exact ⟨T.assignedY,fun i h => (T.offY i h).1⟩

theorem two_upper {r : Nat} (hr : 1 ≤ r) (absent : ¬G.Packed (r+1))
    (size : G.shared.card = 2) : G.Stop (r + (r+2)/3) := by
  obtain ⟨x,y,lt,eq⟩ := G.ordered_pair size
  obtain ⟨v,h,le⟩ := G.two_value hr absent lt eq
  exact ⟨v,h,le.trans (G.twoTable r hr x y).bound⟩

theorem two_necessary {r : Nat} (hr : 1 ≤ r) (absent : ¬G.Packed (r+1))
    {x y : Nat} (lt : x < y) (eq : G.shared = {x,y})
    (tight : ¬G.Stop (r + (r+2)/3 - 1)) :
    let T := G.twoTable r hr x y
    2*T.ceiling-1 ≤ T.delta ∧ T.hi ≤ r+1-T.ceiling := by
  let T := G.twoTable r hr x y
  apply T.equality.mp
  apply Nat.le_antisymm T.bound
  by_contra! short
  apply tight
  obtain ⟨v,h,le⟩ := G.two_value hr absent lt eq
  change _ ≤ T.value at le
  change T.value < r + (r+2)/3 at short
  exact ⟨v,h,by omega⟩

#print axioms two_value
#print axioms two_upper
#print axioms two_necessary
end
end DAG.Graph
