module
public import Raw
@[expose] public section
namespace Build
open LocalTree Tree Enumeration
open scoped Classical
abbrev Tape := Nat → Finset Nat × Bool
def top : Tree → Nat → Nat
  | .leaf, n | .tap _, n => n
  | .both a c, n | .either a c, n => top c (top a n + 1) + 1
theorem start (t : Tree) (n : Nat) : n ≤ top t n := by
  induction t generalizing n with
  | leaf | tap => exact le_rfl
  | both a c ia ic | either a c ia ic =>
    have := ia n
    have := ic (top a n + 1)
    simp only [top]
    omega
theorem branch (op : Bool) (a c : Tree) (n : Nat) :
    top (node op a c) n = top c (top a n + 1) + 1 := by
  cases op <;> rfl

variable {e : Nat → Nat} {P Q : Tape} {t a c : Tree} {n : Nat}
inductive Writes (e : Nat → Nat) (P : Tape) : Tree → Nat → Prop
  | src (n : Nat) (h : P n = (∅,false)) : Writes e P .leaf n
  | ref (n j : Nat) (h : P n = ({e j},true)) : Writes e P (.tap j) n
  | join {a c : Tree} {n : Nat} (op : Bool) (l : Writes e P a n)
      (r : Writes e P c (top a n+1))
      (h : P (top c (top a n+1)+1) = ({top a n,top c (top a n+1)},op)) :
      Writes e P (node op a c) n

theorem change (h : Writes e P t n) (eq : ∀ i, n ≤ i → i ≤ top t n → Q i = P i) :
    Writes e Q t n := by
  induction h with
  | src n h => exact .src n ((eq n le_rfl le_rfl).trans h)
  | ref n j h => exact .ref n j ((eq n le_rfl le_rfl).trans h)
  | @join a c n op _ _ h ia ic =>
    rw [branch] at eq
    have := start a n
    have := start c (top a n + 1)
    exact .join op (ia (fun i u w => eq i u (by omega)))
      (ic (fun i u w => eq i (by omega) (by omega))) ((eq _ (by omega) le_rfl).trans h)

theorem connect (e : Nat → Nat) (a c : Tree) (n : Nat) (op : Bool)
    (l : ∃ P, Writes e P a n) (r : ∃ P, Writes e P c (top a n+1)) :
    ∃ P, Writes e P (node op a c) n := by
  obtain ⟨P,hP⟩ := l
  obtain ⟨Q,hQ⟩ := r
  let u := top a n
  let v := top c (u+1)
  have lt : u < v := start c (u+1)
  refine ⟨fun i => if i ≤ u then P i else if i ≤ v then Q i else ({u,v},op),.join op
    (change hP ?_) (change hQ ?_) ?_⟩
  · exact fun i _ hi => ite_eq_left hi
  · intro i lo hi
    rw [ite_eq_right (show ¬i ≤ u by exact Nat.not_le.mpr lo),ite_eq_left hi]
  · change (if v+1 ≤ u then _ else if v+1 ≤ v then _ else _) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem emit (e : Nat → Nat) (t : Tree) (n : Nat) : ∃ P, Writes e P t n := by
  induction t generalizing n with
  | leaf => exact ⟨fun _ => (∅,false),.src _ rfl⟩
  | tap j => exact ⟨fun _ => ({e j},true),.ref _ j rfl⟩
  | both a c ia ic => exact connect e a c n true (ia n) (ic _)
  | either a c ia ic => exact connect e a c n false (ia n) (ic _)


def refs (pred : Nat → Prop) : Tree → Prop
  | .leaf => True
  | .tap j => pred j
  | .both l r | .either l r => refs pred l ∧ refs pred r

theorem validRefs {k : Nat} {T : Grove k} (h : valid T) (i : Fin (k+1)) :
    refs (fun j => j < i.val) (T i) := by
  obtain ⟨x,hx⟩ := h i
  generalize T i = t at hx ⊢
  induction hx with
  | base => trivial
  | tap j lt => exact lt
  | step op _ _ ia ic => cases op <;> exact ⟨ia,ic⟩

def Edge (R : Nat → Prop) (P : Tape) (n m : Nat) :=
  ∀ i, n ≤ i → i ≤ m → ∀ j ∈ (P i).1, j < i ∧ (R j ∨ n ≤ j)

def Single (R : Nat → Prop) (P : Tape) (n m : Nat) :=
  ∀ j, ¬R j → ∃ y, ∀ i, n ≤ i → i ≤ m → j ∈ (P i).1 → i = y

theorem shape (h : Writes e P t n) (R : Nat → Prop) (s : Nat) (hs : s ≤ n)
    (early : refs (fun j => R (e j) ∧ e j < s) t) :
    Edge R P n (top t n) ∧ Single R P n (top t n) := by
  induction h with
  | src n he =>
    rw [top]
    refine ⟨?_,fun _ _ => ⟨n,fun _ _ _ _ => by omega⟩⟩
    intro i lo hi j hj
    rw [show i = n by omega,he] at hj
    simp at hj
  | ref n u he =>
    rw [top]
    refine ⟨?_,fun _ _ => ⟨n,fun _ _ _ _ => by omega⟩⟩
    intro i lo hi j hj
    rw [show i = n by omega,he] at hj
    have eq : j = e u := Finset.mem_singleton.mp hj
    subst j
    exact ⟨early.2.trans_le (hs.trans lo),Or.inl early.1⟩
  | @join a c n op _ _ he ia ic =>
    have ha := start a n
    have hc := start c (top a n+1)
    rw [branch]
    have pair : refs (fun j => R (e j) ∧ e j < s) a ∧
        refs (fun j => R (e j) ∧ e j < s) c := by cases op <;> exact early
    obtain ⟨la,ua⟩ := ia hs pair.1
    obtain ⟨lc,uc⟩ := ic (by omega) pair.2
    constructor
    · intro i lo hi j hj
      by_cases l : i ≤ top a n
      · exact la i lo l j hj
      by_cases r : i ≤ top c (top a n+1)
      · obtain ⟨lt,h⟩ := lc i (by omega) r j hj
        exact ⟨lt,h.imp_right fun _ => by omega⟩
      rw [show i = top c (top a n+1)+1 by omega,he] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      exact ⟨by omega,Or.inr (by omega)⟩

    · intro j ne
      obtain ⟨x,hx⟩ := ua j ne
      obtain ⟨y,hy⟩ := uc j ne
      refine ⟨if j < top a n then x else if j = top a n ∨ j = top c (top a n+1)
        then top c (top a n+1)+1 else y,?_⟩
      intro i lo hi hj
      by_cases l : i ≤ top a n
      · have := (la i lo l j hj).1
        rw [ite_eq_left (by omega)]
        exact hx i lo l hj
      by_cases r : i ≤ top c (top a n+1)
      · obtain ⟨lt,h⟩ := lc i (by omega) r j hj
        have := h.resolve_left ne
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        exact hy i (by omega) r hj
      rw [show i = top c (top a n+1)+1 by omega,he] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      split_ifs <;> omega

#print axioms emit
#print axioms shape
end Build
