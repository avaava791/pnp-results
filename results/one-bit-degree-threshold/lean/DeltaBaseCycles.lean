import DeltaBasePair
import DeltaFinite

/- Finite obstruction to a binary merge controlled by one repeated signal.
   A clause is a list of equalities between entries of the proposed
   eight-bit table. Each clause has a short contradictory cycle. -/
namespace DeltaBase.Cycles
open Cone DeltaCore DeltaFloor DeltaSpec

abbrev Clause := List (Nat × Nat)

/-- The index of a table entry is 4*r + 2*i + j in bit notation. -/
def idx (a b c : Bool) : Nat :=
  (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)

def table (g u v : Op) (k : Nat) : Bool :=
  g (u (k.testBit 2) (k.testBit 1)) (v (k.testBit 2) (k.testBit 0))

theorem at_idx (g u v : Op) (a b c : Bool) :
    table g u v (idx a b c) = g (u a b) (v a c) := by
  cases a <;> cases b <;> cases c <;> rfl

def clauses : Nat → List Clause
  | 0 => [[(6,7)],[(5,7)],[(4,5)],[(4,7),(0,3)],
          [(4,7),(2,3),(0,1),(5,6)],[(1,3),(4,7),(0,2),(5,6)]]
  | 1 => [[(6,7)],[(4,5)],[(5,7),(4,6)],[(4,7),(5,6)]]
  | 2 => [[(6,7)],[(5,7)],[(5,6)]]
  | 3 => [[(5,7)],[(1,3)],[(4,6)],[(4,5),(6,7)],[(4,7),(5,6)]]
  | _ => [[(6,7)],[(5,7)],[(4,5)],[(4,7)]]

def holds (t : Nat → Bool) (c : Clause) : Bool :=
  c.all fun e => t e.1 == t e.2

def op4 (a b c d : Bool) : Op :=
  fun x y => if x then (if y then d else c) else (if y then b else a)

theorem op4_eq (f : Op) : op4 (f false false) (f false true) (f true false) (f true true) = f := by
  funext x y
  cases x <;> cases y <;> rfl

set_option maxHeartbeats 3000000 in
private theorem needed : ∀ a b c d e f g h i j k l : Bool,
    (clauses 0).any (holds (table (op4 a b c d) (op4 e f g h) (op4 i j k l))) = true := by
  decide +kernel

private theorem others : ∀ a b c d e f g h : Bool, ∀ p : Fin 5, p.val ≠ 0 →
    (clauses p.val).any (holds (fun k => [a,b,c,d,e,f,g,h][k]?.getD false)) = true := by
  decide +kernel

theorem trigger (p : Nat) (hp : p < 5) (g u v : Op) :
    (clauses p).any (holds (table g u v)) = true := by
  by_cases h : p = 0
  · subst p
    rw [← op4_eq g,← op4_eq u,← op4_eq v]
    apply needed
  · let t := table g u v
    have a := others (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) ⟨p,hp⟩ h
    have c : p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
    rcases c with rfl|rfl|rfl|rfl <;> exact a


def row (x : Nat) : Row := x.testBit

def agrees (i j x y : Nat) : Bool :=
  (List.range 6).all fun k => k == i || k == j || row x k == row y k

private theorem agrees_of {i j x y : Nat} (h : agrees i j x y = true) :
    ∀ k < 6, k ≠ i → k ≠ j → row x k = row y k := by
  intro k hk ki kj
  have a := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa [ki,kj] using a

def tag (r i j x : Nat) := idx (row x r) (row x i) (row x j)

def tied (c : Clause) (a b : Nat) : Bool :=
  c.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

private theorem equal_of {c : Clause} {t : Nat → Bool} {a b : Nat}
    (h : holds t c = true) (eq : tied c a b = true) : t a = t b := by
  obtain ⟨⟨x,y⟩,hx,he⟩ := List.any_eq_true.mp eq
  have heq : t x = t y := eq_of_beq (List.all_eq_true.mp h (x,y) hx)
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact heq
  · exact heq.symm

/-- A step to y below 64 preserves the encoder output. An entry 64+y
    records the opposite relation, forced by agreement on the four
    visible coordinates and differing target bits. -/
def path (r i j : Nat) (c : Clause) (first : Nat) : Nat → Bool → List Nat → Bool
  | x, s, [] => (x == first && s)
  | x, s, y :: ys =>
    if y < 64 then
      agrees i j x y && tied c (tag r i j x) (tag r i j y) && path r i j c first y s ys
    else
      agrees 0 3 x (y-64) && (target 2 (row x) != target 2 (row (y-64))) &&
      path r i j c first (y-64) (!s) ys

def loop (r i j : Nat) (c : Clause) : List Nat → Bool
  | [] => false
  | x :: xs => path r i j c x x false xs

def checks (r i j : Nat) : List Clause → List (List Nat) → Bool
  | [], [] => true
  | c :: cs, xs :: rest => loop r i j c xs && checks r i j cs rest
  | _, _ => false

variable {r i j : Nat} {C : Circuit} {g u v : Op} {c : Clause}

private theorem path_sound (ok : Omits C 0)
    (merge : Compress 6 (value C 6) i j (fun x => g (u (x r) (x i)) (v (x r) (x j))))
    (h : holds (table g u v) c = true) (first x : Nat) (s : Bool) (xs : List Nat)
    (pass : path r i j c first x s xs = true) :
    value C 6 (row x) = if s then value C 6 (row first) else !value C 6 (row first) := by
  induction xs generalizing x s with
  | nil =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at pass
    rw [pass.1,pass.2]; rfl
  | cons y ys ih =>
    rw [path] at pass
    split at pass
    · simp only [Bool.and_eq_true] at pass
      have eq := equal_of h pass.1.2
      rw [tag,tag,at_idx,at_idx] at eq
      exact (merge _ _ (agrees_of pass.1.1) eq).trans (ih y s pass.2)
    · simp only [Bool.and_eq_true,bne_iff_ne] at pass
      have ne : value C 6 (row x) ≠ value C 6 (row (y-64)) := by
        intro eq
        exact pass.1.2 (ok _ _ (agrees_of pass.1.1) eq)
      rw [Bool.eq_not_of_ne ne,ih (y-64) (!s) pass.2]
      cases s <;> simp

theorem impossible (ok : Omits C 0)
    (merge : Compress 6 (value C 6) i j (fun x => g (u (x r) (x i)) (v (x r) (x j))))
    (cs : List Clause) (ls : List (List Nat))
    (pass : checks r i j cs ls = true) (trig : cs.any (holds (table g u v)) = true) :
    False := by
  induction cs generalizing ls with
  | nil => simp at trig
  | cons c cs ih =>
    cases ls with
    | nil => simp [checks] at pass
    | cons xs ls =>
      simp only [checks,Bool.and_eq_true] at pass
      simp only [List.any_cons,Bool.or_eq_true] at trig
      rcases trig with h|h
      · cases xs with
        | nil => simp [loop] at pass
        | cons x xs =>
          have e := path_sound ok merge h x x false xs pass.1
          simpa using e.symm
      · exact ih ls pass.2 h

end DeltaBase.Cycles
