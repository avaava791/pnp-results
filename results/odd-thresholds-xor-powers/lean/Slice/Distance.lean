import Slice.TraceLength

/-!
Sharp lower bound on the number of edges in an odd balanced list.
A truncated distance folds the graph into a cycle. Each edge fails
to cross at most one of its alternating cuts. Every cut has to fail
somewhere because the list is odd and balanced. No assumption about
the order, absence of repetitions or connectivity of the list is used.
-/
namespace Slice.Distance
open Slice.MachineColour Slice.MachineColour.V Slice.TraceLength
open scoped Classical
variable {α : Type}

/-- Hitting time truncated at the supplied bound. -/
noncomputable def cap (step : α → α) (g x : α) : Nat → Nat
  | 0 => 0
  | n+1 => if x = g then 0 else cap step g (step x) n + 1

variable (step : α → α) (start g : α)

theorem cap_goal (n : Nat) : cap step g g n = 0 := by
  cases n <;> simp [cap]

theorem cap_grows (x : α) (n : Nat) :
    cap step g x n ≤ cap step g x (n+1) ∧
    cap step g x (n+1) ≤ cap step g x n + 1 := by
  induction n generalizing x with
  | zero => simp [cap]; split <;> decide
  | succ n ih =>
    have h := ih (step x)
    by_cases he : x = g
    · subst x; simp [cap_goal]
    · rw [cap.eq_2 step g x (n+1),cap.eq_2 step g x n,ite_eq_right he,ite_eq_right he]
      omega

theorem cap_full (x : α) (n : Nat)
    (h : ∀ i, i < n → run step x i ≠ g) : cap step g x n = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h0 : x ≠ g := h 0 (by omega)
    have hn : ∀ i, i < n → run step (step x) i ≠ g :=
      fun i hi => h (i+1) (by omega)
    simp [cap,h0,ih _ hn]

/-- L is a half-length parameter. The cycle has 2*L+3 vertices.
The right side uses the distance truncated at L+1. On the left
use the successor's distance truncated at L, then add one edge. -/
noncomputable def position (n : Nat) : V α → Nat
  | left x => 2 * cap step g (step x) n + 1
  | right x => 2 * cap step g x (n+1)
  | tip => 2*n+2

def adjacent (n a b : Nat) : Prop :=
  a+1 = b ∨ b+1 = a ∨ (a = 2*n+2 ∧ b = 0)

theorem legal_positions (fix : step g = g) (n : Nat)
    (full : cap step g (step start) n = n) (e : V α × V α)
    (ok : Legal step start g e) :
    adjacent n (position step g n e.1) (position step g n e.2) := by
  cases ok with
  | stay x =>
    simp only [position,adjacent]
    by_cases h : x = g
    · subst x
      simp [fix,cap_goal]
    · rw [cap.eq_2 step g x n,ite_eq_right h]
      omega
  | tick x =>
    simp only [position,adjacent]
    have := cap_grows step g (step x) n
    omega
  | beginEdge =>
    simp [position,adjacent,full]
  | endEdge => simp [position,adjacent,cap_goal]

/-- The exceptional color index for an edge. -/
def missing (n a b : Nat) : Nat :=
  if a = 2*n+2 ∧ b = 0 then 2*n+2 else min a b

def alternating (j a : Nat) : Bool :=
  decide ((a + (if j < a then 1 else 0)) % 2 = 1)

theorem one_missing {n j a b : Nat} (h : adjacent n a b)
    (hj : j < 2*n+3) (hne : missing n a b ≠ j) :
    alternating j a ≠ alternating j b := by
  unfold missing at hne
  unfold alternating
  rw [Ne,decide_eq_decide]
  unfold adjacent at h
  split at hne <;> split <;> split <;> omega

theorem covering_cuts (pos : V α → Nat) (n : Nat)
    (es : List (V α × V α)) (ok : ∀ e ∈ es, adjacent n (pos e.1) (pos e.2))
    (bal : balanced es) (odd : es.length % 2 = 1) : 2*n+3 ≤ es.length := by
  let miss := fun e : V α × V α => missing n (pos e.1) (pos e.2)
  have cover : List.range (2*n+3) ⊆ es.map miss := by
    intro j hj
    have hlt := List.mem_range.mp hj
    apply Classical.byContradiction
    intro hneg
    let c := fun v => alternating j (pos v)
    have all : ∀ e ∈ es, cut c e = 1 := by
      intro e he
      have hn : miss e ≠ j :=
        fun eq => hneg (List.mem_map.mpr ⟨e,he,eq⟩)
      exact ite_eq_right (one_missing (ok e he) hlt hn)
    have hp := bal c
    rw [count_all c es all] at hp
    omega
  have := List.nodup_range.length_le_of_subset cover
  simpa using this

theorem first_lower (fix : step g = g) {n : Nat}
    (first : First step start g (n+1))
    (es : List (V α × V α)) (ok : ∀ e ∈ es, Legal step start g e)
    (bal : balanced es) (odd : es.length % 2 = 1) : 2*n+3 ≤ es.length := by
  have full : cap step g (step start) n = n :=
    cap_full step g _ n (fun i hi => first.2 (i+1) (by omega))
  exact covering_cuts _ n es (fun e he =>
    legal_positions step start g fix n full e (ok e he)) bal odd

theorem at_least_three (fix : step g = g)
    (es : List (V α × V α)) (ok : ∀ e ∈ es, Legal step start g e)
    (bal : balanced es) (odd : es.length % 2 = 1) : 3 ≤ es.length :=
  covering_cuts _ 0 es (fun e he =>
    legal_positions step start g fix 0 rfl e (ok e he)) bal odd

/-- The least length is exactly 2 max(N,1)+1, with no ordering
restriction on the balanced list. N is the first hitting time. -/
theorem exact_minimum (fix : step g = g) {N : Nat}
    (first : First step start g N) :
    (∃ es, (∀ e ∈ es, Legal step start g e) ∧ balanced es ∧
      es.length % 2 = 1 ∧ es.length = 2 * max N 1 + 1) ∧
    (∀ es, (∀ e ∈ es, Legal step start g e) → balanced es →
      es.length % 2 = 1 → 2 * max N 1 + 1 ≤ es.length) := by
  constructor
  · obtain ⟨es,h,b,len⟩ := first_witness step start g N first
    exact ⟨es,h,b,by omega,len⟩
  · intro es ok bal odd
    cases N with
    | zero => exact at_least_three step start g fix es ok bal odd
    | succ n =>
      have := first_lower step start g fix first es ok bal odd
      omega

end Slice.Distance
