import Bounds

namespace Sharing
open List
variable {X W : Type}

def grid : List (List X) → List (List X)
  | [] => [[]]
  | xs :: tail => xs.flatMap fun x => (grid tail).map (x :: ·)

/-- A single common message must work at every coordinate. -/
def works : Table X W → List X → W → Bool
  | _, [], _ => true
  | p, x :: t, w => p [] x w && works (after p x) t w

def omitted (as : List (List X)) (keep : List X → Bool) : Nat :=
  ((grid as).filter fun t => !keep t).length

theorem grid_sum (xs : List X) (f : X → List (List X)) (p : List X → Bool) :
    ((xs.flatMap f).filter p).length =
      (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [flatMap_cons,filter_append,length_append,map_cons,sum_cons,ih]

theorem omitted_step (xs : List X) (tail : List (List X)) (keep : List X → Bool) :
    omitted (xs :: tail) keep =
      (xs.map fun x => omitted tail (fun t => keep (x :: t))).sum := by
  unfold omitted
  rw [grid, grid_sum]
  simp only [List.filter_map, length_map, Function.comp_def]

/-- The recursion really counts uncovered ambient tuples. -/
theorem misses_eq (as : List (List X)) (p : Table X W) (ws : List W) :
    misses as p ws = omitted as (fun t => ws.any (works p t)) := by
  induction as generalizing p ws with
  | nil => cases ws <;> simp [omitted,grid,works,misses]
  | cons xs tail ih =>
    rw [misses, omitted_step]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [ih]
    congr 1
    funext t
    simp only [works, List.any_filter]

theorem shrink (xs : List X) (f g : X → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true) :
    (xs.filter f).length ≤ (xs.filter g).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have b := ih fun y hy => h y (by simp [hy])
    have a := h x (by simp)
    cases hf : f x <;> cases hg : g x <;> simp [hf,hg] at a ⊢ <;> omega

theorem promise_bound (as : List (List X)) (p : Table X W) (ws : List W)
    (keep : List X → Bool) (len : ∀ xs ∈ as, 2 ≤ xs.length)
    (hard : Local ws as p)
    (cover : ∀ t ∈ grid as, keep t = true → ∃ w ∈ ws, works p t w = true) :
    bound (sizes as) 1 ws.length ≤ omitted as keep := by
  have h := converse as p ws len hard
  rw [misses_eq] at h
  apply Nat.le_trans h
  unfold omitted
  apply shrink
  intro t ht hf
  simp only [Bool.not_eq_true'] at hf ⊢
  cases hkt : keep t with
  | false => rfl
  | true =>
    have yes := List.any_eq_true.mpr (cover t ht hkt)
    simp [hf] at yes

/-- Robust halving, for an arbitrary promised set of tuples. -/
theorem robust (as : List (List X)) (p : Table X W) (ws : List W)
    (keep : List X → Bool) (len : ∀ xs ∈ as, 2 ≤ xs.length)
    (hard : Local ws as p)
    (cover : ∀ t ∈ grid as, keep t = true → ∃ w ∈ ws, works p t w = true) :
    2 ^ as.length ≤ ws.length + omitted as keep := by
  have h := Nat.le_trans (bound_floor (sizes as) 1 ws.length)
    (promise_bound as p ws keep len hard cover)
  simp only [Nat.one_mul, sizes, length_map] at h
  omega

theorem one_bit (as : List (List X)) (p : Table X W) (ws : List W)
    (keep : List X → Bool) (len : ∀ xs ∈ as, 2 ≤ xs.length)
    (hard : Local ws as p)
    (cover : ∀ t ∈ grid as, keep t = true → ∃ w ∈ ws, works p t w = true)
    (b : Nat) (k : as.length = b + 1) (budget : ws.length ≤ 2^b) :
    2^b ≤ omitted as keep := by
  have h := robust as p ws keep len hard cover
  rw [k, Nat.pow_succ] at h
  omega
end Sharing
