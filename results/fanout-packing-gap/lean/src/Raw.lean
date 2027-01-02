module
public import Extremal
@[expose] public section
namespace DAG
open LocalTree LocalTree.Tree
open scoped Classical
noncomputable section
structure Raw where
  out : Nat
  pred : Nat → Finset Nat
  isAnd : Nat → Bool
  earlier : ∀ i, ∀ j ∈ pred i, j < i
namespace Raw
variable (G : Raw)
def nodes := Finset.range (G.out+1)
def degree (j : Nat) := (G.nodes.filter (fun i => j ∈ G.pred i)).card
def shared := G.nodes.filter (fun j => 2 ≤ G.degree j)
def roots := insert G.out G.shared

theorem inside {i : Nat} : i ∈ G.nodes ↔ i ≤ G.out := by simp [nodes]; omega
def gate (i : Nat) (x v : Reading) : Prop :=
  if G.pred i = ∅ then x i = true else
    if G.isAnd i then ∀ j ∈ G.pred i, v j = true else ∃ j ∈ G.pred i, v j = true

def run (x : Reading) (i : Nat) : Bool :=
  decide (G.gate i x (fun j => if _h : j < i then run x j else false))
termination_by i

theorem run_eq (x : Reading) (i : Nat) : G.run x i = true ↔ G.gate i x (G.run x) := by
  rw [run,decide_eq_true_eq]
  unfold gate
  split
  · exact Iff.rfl
  · split
    · refine forall_congr' (fun j => forall_congr' fun hj => ?_)
      dsimp only
      rw [dite_eq_left (G.earlier i j hj)]
    · refine exists_congr (fun j => and_congr_right fun hj => ?_)
      dsimp only
      rw [dite_eq_left (G.earlier i j hj)]

def Packed (p : Nat) :=
  ∃ x : Fin p → Reading, (∀ i, G.run (x i) G.out = true) ∧
    ∀ i j, i ≠ j → ∀ u ∈ G.nodes, G.pred u = ∅ →
      ¬(x i u = true ∧ x j u = true)

def Stop (b : Nat) :=
  ∃ x, G.run x G.out = false ∧
    (∑ i ∈ G.nodes, if G.pred i = ∅ then leafDebt (x i) else 0) ≤ b

#print axioms run_eq
end Raw
end
end DAG
