module
public import Tape
@[expose] public section
namespace Build
open LocalTree Tree Enumeration
open scoped Classical

def get (x : Reading) : (t : Tree) → Nat → t.Input
  | .leaf, n => x n
  | .tap _, _ => ()
  | .both a c, n | .either a c, n => (get x a n,get x c (top a n+1))

theorem agree {x y : Reading} (t : Tree) (n : Nat)
    (same : ∀ i, n ≤ i → i ≤ top t n → x i = y i) : get x t n = get y t n := by
  induction t generalizing n with
  | leaf => exact same n le_rfl le_rfl
  | tap => rfl
  | both a c ia ic | either a c ia ic =>
    rw [top] at same
    have := start a n
    have := start c (top a n+1)
    exact congrArg₂ Prod.mk (ia n (fun i u w => same i u (by omega)))
      (ic (top a n+1) (fun i u w => same i (by omega) (by omega)))

theorem onto (t : Tree) (n : Nat) (z : t.Input) : ∃ x, get x t n = z := by
  induction t generalizing n with
  | leaf => exact ⟨fun _ => z,rfl⟩
  | tap => exact ⟨fun _ => false,rfl⟩
  | both a c ia ic | either a c ia ic =>
    obtain ⟨x,hx⟩ := ia n z.1
    obtain ⟨y,hy⟩ := ic (top a n+1) z.2
    let v := fun i => if i ≤ top a n then x i else y i
    have left : get v a n = get x a n := agree _ _ (fun _ _ hi => ite_eq_left hi)
    have right : get v c (top a n+1) = get y c (top a n+1) :=
      agree _ _ (fun _ lo _ => ite_eq_right (by omega))
    exact ⟨v,congrArg₂ Prod.mk (left.trans hx) (right.trans hy)⟩

variable {e : Nat → Nat} {P : Tape} {t : Tree} {n : Nat}

def separate (P : Tape) (n m : Nat) (x y : Reading) :=
  ∀ i, n ≤ i → i ≤ m → (P i).1 = ∅ → ¬(x i = true ∧ y i = true)

theorem apart (h : Writes e P t n) (x y : Reading) :
    t.disj (get x t n) (get y t n) ↔ separate P n (top t n) x y := by
  induction h with
  | src n he =>
    rw [top]
    exact ⟨fun h i lo hi _ => (show i=n by omega).symm ▸ h,fun h => h n le_rfl le_rfl (by rw [he])⟩
  | ref n j he =>
    rw [top]
    refine ⟨fun _ i lo hi h => ?_,fun _ => trivial⟩
    rw [show i=n by omega,he] at h
    simp at h
  | @join a c n op _ _ he ia ic =>
    rw [branch]
    have := start a n
    have := start c (top a n+1)
    have eq : separate P n (top c (top a n+1)+1) x y ↔
        separate P n (top a n) x y ∧ separate P (top a n+1) (top c (top a n+1)) x y := by
      constructor
      · exact fun hh => ⟨fun i lo hi => hh i lo (by omega),fun i lo hi =>
          hh i (by omega) (by omega)⟩
      rintro ⟨l,r⟩ i lo hi empty
      by_cases left : i ≤ top a n
      · exact l i lo left empty
      by_cases right : i ≤ top c (top a n+1)
      · exact r i (by omega) right empty
      rw [show i = top c (top a n+1)+1 by omega,he] at empty
      simp at empty
    rw [eq,← ia,← ic]
    cases op <;> rfl

def bill (P : Tape) (x : Reading) (m : Nat) :=
  ∑ j ∈ Finset.range m, if (P j).1 = ∅ then leafDebt (x j) else 0

theorem more (P : Tape) (x : Reading) (m : Nat) :
    bill P x (m+1) = bill P x m + (if (P m).1 = ∅ then leafDebt (x m) else 0) :=
  Finset.sum_range_succ _ _

theorem amount (h : Writes e P t n) (x : Reading) :
    bill P x (top t n+1) = bill P x n + t.removed (get x t n) := by
  induction h with
  | src n he | ref n _ he => simp [top,more,he,removed,get]
  | @join a c n op _ _ he ia ic =>
    rw [branch,more,he,ic,ia]
    cases op <;> simp [node,removed,get,Nat.add_assoc]

theorem eval (h : Writes e P t n) (G : DAG.Raw)
    (p : ∀ i, G.pred i = (P i).1) (b : ∀ i, G.isAnd i = (P i).2) (x : Reading) :
    G.run x (top t n) = true ↔ t.holds (G.run x ∘ e) (get x t n) := by
  induction h with
  | src n he => simp [top,G.run_eq,DAG.Raw.gate,p,he,holds,get]; rfl
  | ref n j he => simp [top,G.run_eq x n,DAG.Raw.gate,p,b,he,holds]
  | @join a c n op _ _ he ia ic =>
    rw [branch,G.run_eq,DAG.Raw.gate,p,b,he]
    cases op <;> simp [ia,ic,node,holds,get]

#print axioms onto
#print axioms apart
#print axioms amount
#print axioms eval
end Build
