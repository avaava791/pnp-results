module
public import DAG
public import History
@[expose] public section
namespace DAG.Expr
open LocalTree LocalTree.Tree
open scoped Classical
noncomputable section

def useAt (e : Expr) (i : Nat) := e.weight (fun j => if j=i then 1 else 0) (fun _ => 0)

theorem congr_fill (e : Expr) {x y : Reading}
    (h : ∀ i, 0 < e.useAt i → x i = y i) : e.fill x = e.fill y := by
  induction e with
  | source j => exact h j (by simp [useAt,weight])
  | wire => rfl
  | label j e ih => exact ih (by simpa [useAt,weight] using h)
  | join b a c ia ic =>
    have l := ia (fun i hi => h i (Nat.add_pos_left hi _))
    have r := ic (fun i hi => h i (Nat.add_pos_right _ hi))
    cases b <;> exact congrArg₂ Prod.mk l r

theorem fill_surj (e : Expr) (h : ∀ i, e.useAt i ≤ 1) (z : e.erase.Input) :
    ∃ x, e.fill x = z := by
  induction e with
  | source => exact ⟨fun _ => z,rfl⟩
  | wire => exact ⟨fun _ => false,Subsingleton.elim (α:=Unit) _ _⟩
  | label j e ih => exact ih (by simpa [useAt,weight] using h) z
  | join b a c ia ic =>
    have bound (i) : a.useAt i + c.useAt i ≤ 1 := h i
    have pair (u : a.erase.Input) (v : c.erase.Input) :
        ∃ x, a.fill x = u ∧ c.fill x = v := by
      obtain ⟨l,hl⟩ := ia (fun i => by have := bound i; omega) u
      obtain ⟨r,hr⟩ := ic (fun i => by have := bound i; omega) v
      refine ⟨fun i => if 0 < a.useAt i then l i else r i, ?_,?_⟩
      · exact (a.congr_fill (fun i hi => ite_eq_left hi)).trans hl
      · exact (c.congr_fill (fun i hi => ite_eq_right (by have := bound i; omega))).trans hr
    cases b <;> obtain ⟨x,h1,h2⟩ := pair z.1 z.2 <;> exact ⟨x,congrArg₂ Prod.mk h1 h2⟩

theorem apart (e : Expr) (x y : Reading) (h : e.erase.disj (e.fill x) (e.fill y))
    (i : Nat) (a : x i = true) (b : y i = true) : e.useAt i = 0 := by
  induction e with
  | source j =>
    have ne : j ≠ i := by intro he; subst j; exact h ⟨a,b⟩
    simp [useAt,weight,ne]
  | wire => rfl
  | label j e ih => simpa [useAt,weight] using ih h
  | join op l r il ir =>
    change l.useAt i + r.useAt i = 0
    cases op <;> exact congrArg₂ Nat.add (il h.1) (ir h.2)

theorem monotone (e : Expr) {x r s : Reading} {P : Nat → Prop}
    (safe : e.safe P) (h : ∀ j, P j → r j = true → s j = true) :
    e.eval x r → e.eval x s := by
  induction e with
  | source => exact id
  | wire j => exact h j safe
  | label _ _ ih => exact ih safe
  | join op l q il iq =>
    cases op
    · exact Or.imp (il safe.1) (iq safe.2)
    · exact fun a => ⟨il safe.1 a.1,iq safe.2 a.2⟩

theorem price_eq (e : Expr) (p : Nat) {r s : Reading} {P : Nat → Prop}
    (safe : e.safe P) (h : ∀ j, P j → r j = s j) :
    e.erase.price p r = e.erase.price p s := by
  induction e with
  | source => rfl
  | wire j => simp [erase,Tree.price,h j safe]
  | label _ _ ih => exact ih safe
  | join op l q il iq =>
    cases op <;> simp [erase, Tree.price,il safe.1,iq safe.2]
end
end DAG.Expr

namespace DAG.Graph
open LocalTree LocalTree.Tree
open scoped Classical
noncomputable section
variable (G : Graph)

theorem uses (i : Nat) :
    (∑ j ∈ G.roots, (G.tree j).useAt i) = if i ∈ G.nodes ∧ G.pred i = ∅ then 1 else 0 := by
  unfold Expr.useAt
  rw [G.total_weight]
  have eq (j) : G.bill (fun k => if k=i then 1 else 0) (fun _ => 0) j =
      if j=i then (if G.pred i = ∅ then 1 else 0) else 0 := by
    by_cases h : j=i <;> simp [h,bill]
  simp_rw [eq]
  by_cases hi : i ∈ G.nodes
  · rw [Finset.sum_eq_single_of_mem i hi (by intro j _ h; simp [h])]
    simp [hi]
  · rw [Finset.sum_eq_zero (by intro j hj; have h : j ≠ i := fun e => hi (e ▸ hj); simp [h])]
    simp [hi]

theorem glue (z : ∀ j, (G.tree j).erase.Input) :
    ∃ x, ∀ j ∈ G.roots, (G.tree j).fill x = z j := by
  have small (i) : (∑ j ∈ G.roots, (G.tree j).useAt i) ≤ 1 := by
    rw [G.uses]; split <;> omega
  have get (j) (hj : j ∈ G.roots) : ∃ x, (G.tree j).fill x = z j := by
    apply Expr.fill_surj
    intro i
    have h := G.roots.sum_erase_add (fun k => (G.tree k).useAt i) hj
    have := small i
    omega
  let active := fun i j => j ∈ G.roots ∧ 0 < (G.tree j).useAt i
  have unique (i j k) (hj : active i j) (hk : active i k) : j = k := by
    by_contra ne
    obtain ⟨hj,aj⟩ := hj
    obtain ⟨hk,ak⟩ := hk
    have h := G.roots.sum_erase_add (fun l => (G.tree l).useAt i) hk
    have h' := (G.roots.erase k).sum_erase_add (fun l => (G.tree l).useAt i)
      (Finset.mem_erase.mpr ⟨ne,hj⟩)
    have := small i
    omega
  let x := fun i => if h : ∃ j, active i j then
    (get h.choose h.choose_spec.1).choose i else false
  refine ⟨x, fun j hj => ?_⟩
  apply Eq.trans _ (get j hj).choose_spec
  apply Expr.congr_fill
  intro i hi
  have h : ∃ k, active i k := ⟨j,hj,hi⟩
  dsimp only [x]
  rw [dite_eq_left h]
  have e := unique i _ j h.choose_spec ⟨hj,hi⟩
  subst j
  rfl
end
#print axioms uses
#print axioms glue
end DAG.Graph
