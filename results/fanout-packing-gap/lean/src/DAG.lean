module
public import Local
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section
namespace DAG
open LocalTree LocalTree.Tree
open scoped Classical
noncomputable section

/-- Vertices are 0,...,out. A node without predecessors is a private input.
    Padding past out is ignored and may have empty predecessor sets. -/
structure Graph where
  out : Nat
  pred : Nat → Finset Nat
  isAnd : Nat → Bool
  earlier : ∀ i, ∀ j ∈ pred i, j < i
  live : ∀ j, j < out → ∃ i, i ≤ out ∧ j ∈ pred i

inductive Expr
  | source (i : Nat)
  | wire (i : Nat)
  | label (i : Nat) (child : Expr)
  | join (op : Bool) (left right : Expr)

namespace Expr
def erase : Expr → Tree
  | source _ => .leaf
  | wire i => .tap i
  | label _ t => t.erase
  | join op a b => if op then .both a.erase b.erase else .either a.erase b.erase

def fill (x : Reading) : (e : Expr) → e.erase.Input
  | source i => x i
  | wire _ => ()
  | label _ t => t.fill x
  | join true a b => (a.fill x,b.fill x)
  | join false a b => (a.fill x,b.fill x)

def eval (x w : Reading) (e : Expr) := e.erase.holds w (e.fill x)

/-- Source and gate labels are charged independently; references are free. -/
def weight (f g : Nat → Nat) : Expr → Nat
  | source i => f i
  | wire _ => 0
  | label i t => g i + t.weight f g
  | join _ a b => a.weight f g + b.weight f g

def safe (ok : Nat → Prop) : Expr → Prop
  | source _ => True
  | wire i => ok i
  | label _ t => t.safe ok
  | join _ a b => a.safe ok ∧ b.safe ok

def fold (op : Bool) (child : Nat → Expr) (base : Expr) : List Nat → Expr
  | [] => base
  | j :: js => join op (child j) (fold op child base js)

theorem fold_weight (op : Bool) (child : Nat → Expr) (base : Expr) (f g : Nat → Nat)
    (l : List Nat) (hn : l.Nodup) :
    (fold op child base l).weight f g =
      base.weight f g + ∑ j ∈ l.toFinset, (child j).weight f g := by
  induction l with
  | nil => simp [fold]
  | cons j js ih =>
    obtain ⟨hnj,hnd⟩ := List.nodup_cons.mp hn
    rw [fold,weight,ih hnd,List.toFinset_cons,Finset.sum_insert (by simpa using hnj)]
    omega

theorem fold_safe (op : Bool) (child : Nat → Expr) (base : Expr) (ok : Nat → Prop)
    (l : List Nat) (hb : base.safe ok) (hs : ∀ j ∈ l, (child j).safe ok) :
    (fold op child base l).safe ok := by
  induction l with
  | nil => exact hb
  | cons j js ih =>
    exact ⟨hs j (by simp),ih (fun i hi => hs i (by simp [hi]))⟩

theorem fold_eval (op : Bool) (child : Nat → Expr) (base : Expr) (x w : Reading)
    (l : List Nat) : (fold op child base l).eval x w ↔
      if op then base.eval x w ∧ ∀ i ∈ l, (child i).eval x w
      else base.eval x w ∨ ∃ i ∈ l, (child i).eval x w := by
  induction l with
  | nil => cases op <;> simp [fold]
  | cons j js ih =>
    cases op
    · change (child j).eval x w ∨ (fold false child base js).eval x w ↔ _
      simp only [ih, Bool.false_eq_true, ↓reduceIte, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      exact or_left_comm
    · change (child j).eval x w ∧ (fold true child base js).eval x w ↔ _
      simp only [ih, ↓reduceIte, List.forall_mem_cons]
      exact and_left_comm

theorem removed_eq (e : Expr) (x : Reading) :
    e.erase.removed (e.fill x) = e.weight (fun i => leafDebt (x i)) (fun _ => 0) := by
  induction e with
  | source | wire => rfl
  | label i t ih => simpa [weight,erase,fill] using ih
  | join op a b ha hb =>
    cases op <;> exact congrArg₂ Nat.add ha hb

end Expr

namespace Graph
variable (G : Graph)

def nodes := Finset.range (G.out+1)
def degree (j : Nat) := (G.nodes.filter (fun i => j ∈ G.pred i)).card
def shared := G.nodes.filter (fun j => 2 ≤ G.degree j)
def roots := insert G.out G.shared

theorem inside {i : Nat} : i ∈ G.nodes ↔ i ≤ G.out := by simp [nodes]; omega

theorem root_count : G.roots.card = G.shared.card + 1 := by
  apply Finset.card_insert_of_notMem
  intro h
  have h2 := (Finset.mem_filter.mp h).2
  have pos : 0 < G.degree G.out := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact (G.earlier i G.out he).not_ge (G.inside.mp hi)

def body (i : Nat) (child : Nat → Expr) : Expr :=
  match (G.pred i).toList with
  | [] => .source i
  | j :: js => .label i (Expr.fold (G.isAnd i) child (child j) js)

def tree (i : Nat) : Expr :=
  G.body i (fun j => if _h : j < i then
     if j ∈ G.shared then .wire j else tree j
    else .wire j)
termination_by i

def bill (f g : Nat → Nat) (i : Nat) := if G.pred i = ∅ then f i else g i

theorem tree_weight (f g : Nat → Nat) (i : Nat) :
    (G.tree i).weight f g = G.bill f g i +
      ∑ j ∈ G.pred i, if j ∈ G.shared then 0 else (G.tree j).weight f g := by
  let C (j : Nat) := if h : j < i then
      if j ∈ G.shared then Expr.wire j else G.tree j
    else Expr.wire j
  have ce (j : Nat) (hj : j ∈ G.pred i) : (C j).weight f g =
      if j ∈ G.shared then 0 else (G.tree j).weight f g := by
    unfold C
    rw [dite_eq_left (G.earlier i j hj)]
    split <;> rfl
  have he := (G.pred i).toList_toFinset
  have hn := (G.pred i).nodup_toList
  rw [tree,← Finset.sum_congr (rfl : G.pred i = G.pred i) ce]
  change (G.body i C).weight f g = _
  unfold body bill
  cases e : (G.pred i).toList with
  | nil =>
    rw [e] at he
    simp only [List.toFinset_nil] at he
    simp [← he,Expr.weight]
  | cons j js =>
    rw [e] at he hn
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    have ne : G.pred i ≠ ∅ := by rw [← he];simp
    rw [ite_eq_right ne,Expr.weight,Expr.fold_weight _ _ _ _ _ _ h2]
    rw [← he,List.toFinset_cons,Finset.sum_insert (by simpa using h1)]

theorem private_degree (j : Nat) (hj : j ∈ G.nodes) (hr : j ∉ G.roots) :
    G.degree j = 1 := by
  have hle := G.inside.mp hj
  have hn : j ≠ G.out := fun e => hr (by simp [roots,e])
  have ns : ¬ 2 ≤ G.degree j :=
    fun h => hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj,h⟩))
  have pos : 0 < G.degree j := by
    obtain ⟨i,hi,e⟩ := G.live j (by omega)
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨G.inside.mpr hi,e⟩⟩
  omega

theorem edge_sum (f : Nat → Nat) :
    (∑ i ∈ G.nodes, ∑ j ∈ G.pred i, f j) =
      ∑ j ∈ G.nodes, G.degree j * f j := by
  calc
    _ = ∑ i ∈ G.nodes, ∑ j ∈ G.nodes, if j ∈ G.pred i then f j else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_filter]
      have eq : G.nodes.filter (fun j => j ∈ G.pred i) = G.pred i := by
        ext j
        rw [Finset.mem_filter]
        exact ⟨And.right,fun e => ⟨G.inside.mpr (le_trans (G.earlier i j e).le (G.inside.mp hi)),e⟩⟩
      rw [eq]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_filter,Finset.sum_const]
      rfl

theorem total_weight (f g : Nat → Nat) :
    (∑ i ∈ G.roots, (G.tree i).weight f g) =
    ∑ i ∈ G.nodes, G.bill f g i := by
  let W (i : Nat) := (G.tree i).weight f g
  have sub : G.roots ⊆ G.nodes := by
    intro i hi
    rcases Finset.mem_insert.mp hi with e|h
    · exact G.inside.mpr e.le
    · exact (Finset.mem_filter.mp h).1
  have h1 : (∑ i ∈ G.nodes, W i) =
      (∑ i ∈ G.nodes, G.bill f g i) +
      ∑ j ∈ G.nodes, G.degree j * (if j ∈ G.shared then 0 else W j) := by
    rw [← G.edge_sum (fun j => if j ∈ G.shared then 0 else W j), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => G.tree_weight f g i)
  have h2 : (∑ j ∈ G.nodes, G.degree j * (if j ∈ G.shared then 0 else W j)) =
      ∑ j ∈ G.nodes \ G.roots, W j := by
    have hr : G.nodes \ G.roots = G.nodes.filter (fun j => j ∉ G.roots) := by
      ext i; simp
    rw [hr,Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro j hj
    by_cases e : j ∈ G.roots
    · rw [ite_eq_right (not_not.mpr e)]
      rcases Finset.mem_insert.mp e with rfl|hs
      · have hy : G.degree G.out = 0 := by
          apply Nat.eq_zero_of_not_pos
          intro pos
          obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
          obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
          exact (G.earlier i G.out he).not_ge (G.inside.mp hi)
        rw [hy,Nat.zero_mul]
      · rw [ite_eq_left hs,Nat.mul_zero]
    · have ns : j ∉ G.shared := fun h => e (Finset.mem_insert_of_mem h)
      rw [ite_eq_left e,ite_eq_right ns,G.private_degree j hj e,Nat.one_mul]
  have h3 := Finset.sum_sdiff (f := W) sub
  rw [h2] at h1
  change (∑ i ∈ G.roots, W i) = _
  omega

theorem exactly_once {u : Nat} (h : u ∈ G.nodes) :
    (∑ i ∈ G.roots, (G.tree i).weight (fun j => if j = u then 1 else 0)
      (fun j => if j = u then 1 else 0)) = 1 := by
  rw [G.total_weight,Finset.sum_eq_single_of_mem u h]
  · simp [bill]
  · intro j _ ne
    simp [bill,ne]

theorem deletion_count (x : Reading) :
    (∑ i ∈ G.roots, (G.tree i).erase.removed ((G.tree i).fill x)) =
    ∑ i ∈ G.nodes, (if G.pred i = ∅ then leafDebt (x i) else 0) := by
  simp only [Expr.removed_eq]
  exact G.total_weight _ _

theorem tree_safe (i : Nat) :
    (G.tree i).safe (fun j => j ∈ G.shared ∧ j < i) := by
  suffices aux : ∀ n, ∀ bound, n ≤ bound →
      (G.tree n).safe (fun j => j ∈ G.shared ∧ j < bound) from aux i i le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro bound hn
    let C (j : Nat) := if h : j < n then
      if j ∈ G.shared then Expr.wire j else G.tree j
      else Expr.wire j
    have good (j : Nat) (hj : j ∈ G.pred n) :
        (C j).safe (fun k => k ∈ G.shared ∧ k < bound) := by
      have lt := G.earlier n j hj
      unfold C
      rw [dite_eq_left lt]
      split
      · exact ⟨by assumption,lt.trans_le hn⟩
      · exact ih j lt bound (lt.le.trans hn)
    rw [tree]
    change (G.body n C).safe _
    unfold body
    cases he : (G.pred n).toList with
    | nil => exact True.intro
    | cons j js =>
      have all : ∀ q ∈ j :: js, (C q).safe (fun k => k ∈ G.shared ∧ k < bound) := by
        rw [← he]
        exact fun q hq => good q (Finset.mem_toList.mp hq)
      exact Expr.fold_safe _ _ _ _ _ (all j (by simp)) (fun q hq => all q (by simp [hq]))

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

theorem body_eval (x w : Reading) (i : Nat) (C : Nat → Expr)
    (he : ∀ j ∈ G.pred i, (C j).eval x w ↔ w j = true) :
    (G.body i C).eval x w ↔ G.gate i x w := by
  unfold body gate
  have ht := (G.pred i).toList_toFinset
  cases e : (G.pred i).toList with
  | nil =>
    rw [e,List.toFinset_nil] at ht
    rw [ite_eq_left ht.symm]
    exact Iff.rfl
  | cons j js =>
    rw [e] at ht
    have ne : G.pred i ≠ ∅ := by rw [← ht];simp
    rw [ite_eq_right ne]
    change (Expr.fold (G.isAnd i) C (C j) js).eval x w ↔ _
    rw [Expr.fold_eval]
    split
    · suffices hh : (∀ q ∈ j :: js, (C q).eval x w) ↔ ∀ q ∈ G.pred i, w q = true by
        simpa only [List.forall_mem_cons] using hh
      rw [← e]
      simp only [Finset.mem_toList]
      exact forall_congr' fun q => forall_congr' fun hq => he q hq
    · suffices hh : (∃ q ∈ j :: js, (C q).eval x w) ↔ ∃ q ∈ G.pred i, w q = true by
        simpa only [List.mem_cons, or_and_right, exists_or, exists_eq_left] using hh
      rw [← e]
      simp only [Finset.mem_toList]
      exact exists_congr fun q => and_congr_right fun hq => he q hq

theorem semantics (x : Reading) (i : Nat) :
    (G.tree i).eval x (G.run x) ↔ G.run x i = true := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [tree,G.run_eq x i]
    apply G.body_eval
    intro j hj
    have lt := G.earlier i j hj
    rw [dite_eq_left lt]
    split
    · exact Iff.rfl
    · exact ih j lt

end Graph
end
end DAG
#print axioms DAG.Expr.fold_weight
#print axioms DAG.Expr.fold_safe
#print axioms DAG.Expr.fold_eval
#print axioms DAG.Expr.removed_eq
#print axioms DAG.Graph.inside
#print axioms DAG.Graph.root_count
#print axioms DAG.Graph.tree_weight
#print axioms DAG.Graph.private_degree
#print axioms DAG.Graph.edge_sum
#print axioms DAG.Graph.total_weight
#print axioms DAG.Graph.exactly_once
#print axioms DAG.Graph.deletion_count
#print axioms DAG.Graph.tree_safe
#print axioms DAG.Graph.run_eq
#print axioms DAG.Graph.body_eval
#print axioms DAG.Graph.semantics
