module
public import Square

/- Each row chooses true or false. A true row pays zero. A false row pays
   at most the number of previous true rows, with no other restriction. -/
@[expose] public section
namespace Upper

structure Row where
  old : Nat
  win : Bool
  pay : Nat

def Row.next (r : Row) := r.old + r.pay

def Legal : Nat → List Row → Prop
  | _, [] => True
  | n, r::rs =>
    if r.win then r.pay = 0 ∧ Legal (n+1) rs else r.pay ≤ n ∧ Legal n rs

abbrev Choices := List (Row × Bool)

def costs (f : Row → Nat) (xs : Choices) : Marked := xs.map fun x => (f x.1,x.2)

def wins : Choices → Nat
  | [] => 0
  | (r,b)::xs => (if b && r.win then 1 else 0) + wins xs

def losses : Choices → Nat
  | [] => 0
  | (r,b)::xs => (if b && !r.win then 1 else 0) + losses xs

theorem rows_total (f : Row → Nat) (xs : Choices) :
    wins xs + losses xs = yes (costs f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r,b⟩ := x
    cases b <;> cases h : r.win <;>
      simp [wins,losses,costs,yes,h] at * <;> omega

theorem rows_same (f g : Row → Nat) (xs : Choices) :
    yes (costs f xs) = yes (costs g xs) :=
  (rows_total f xs).symm.trans (rows_total g xs)

theorem costs_update (xs : Choices) :
    weight (costs Row.next xs) = weight (costs Row.old xs) + weight (costs Row.pay xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r,b⟩ := x
    cases b <;> simp [costs,weight,Row.next] at * <;> omega

theorem growth (xs : Choices) (n : Nat) (ok : Legal n (xs.map Prod.fst)) :
    weight (costs Row.pay xs) ≤ inversions (costs Row.old xs) +
      (n + wins xs) * losses xs := by
  induction xs generalizing n with
  | nil => simp [costs,weight,inversions,wins,losses]
  | cons x xs ih =>
    obtain ⟨r,b⟩ := x
    have count := rows_total Row.old xs
    cases h : r.win
    · simp only [List.map_cons,Legal,h,Bool.false_eq_true,ite_false] at ok
      have sub := ih n ok.2
      cases b <;>
        simp [costs,weight,inversions,wins,losses,h,Nat.mul_add] at sub count ⊢ <;> omega
    · simp only [List.map_cons,Legal,h,ite_true] at ok
      have sub := ih (n+1) ok.2
      cases b <;>
        simp [costs,weight,inversions,wins,losses,h,ok.1,Nat.add_mul] at sub count ⊢ <;> omega

theorem growth_cap (xs : Choices) (ok : Legal 0 (xs.map Prod.fst)) :
    weight (costs Row.pay xs) ≤ inversions (costs Row.old xs) + H (yes (costs Row.old xs)) := by
  have h := growth xs 0 ok
  rw [Nat.zero_add] at h
  have cap := product (wins xs) (losses xs)
  rw [rows_total Row.old xs] at cap
  omega

def cap (p m : Nat) := p*p + m * H p

-- A bound for every subset, prior to any reordering. The unrounded
-- expression leaves a strictly positive gap for proper nonempty subsets.
theorem before_sort (p m : Nat) (xs : Choices)
    (sorted : Desc (values (costs Row.old xs)))
    (bound : PrefixBound p (cap p m) (values (costs Row.old xs)))
    (ok : Legal 0 (xs.map Prod.fst)) :
    let h := yes (costs Row.next xs)
    p * (weight (costs Row.next xs) + h*h) ≤ cap p m * h + p * H h := by
  have old := sequence_bound _ sorted bound
  have change := growth_cap xs ok
  have pay := Nat.mul_le_mul_left p change
  dsimp only
  rw [costs_update,rows_same Row.next Row.old]
  simp only [Nat.mul_add] at old pay ⊢
  omega

#print axioms growth
#print axioms growth_cap
#print axioms before_sort

end Upper
