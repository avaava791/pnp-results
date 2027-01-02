module
public import Laws
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Lower
open Enumeration

/-- Round 9's equal-capacity target for k = 2m, r = 2q+1. -/
def score (m q : Nat) := (m+1)*(q+1) + (q + q/(2*m+1))/2

theorem score_resource (m q : Nat) :
    score m q = (m+1)*(q+1+q/(2*m+1)) + (q%(2*m+1))/2 := by
  let t := q/(2*m+1)
  let u := q%(2*m+1)
  have eq : (2*m+1)*t + u = q := Nat.div_add_mod _ _
  have split : q + t = u + 2*((m+1)*t) := by rw [← eq]; ring
  change (m+1)*(q+1) + (q+t)/2 = (m+1)*(q+1+t)+u/2
  rw [split,Nat.mul_add (m+1) (q+1) t]
  omega

/-- Increase the bundle size by t = floor(q/(2m+1)). The remaining budget
    u = q mod (2m+1) pays twice the number of final guard leaves. -/
theorem all_even_odd (m q : Nat) : score m q ≤ M (2*m) (2*q+1) := by
  by_cases pos : 2 ≤ m
  · let t := q/(2*m+1)
    let u := q%(2*m+1)
    have eq : (2*m+1)*t + u = q := Nat.div_add_mod _ _
    have t0 := Nat.zero_le t
    have room : (2*m)*(q+1+t)+(2*(u/2)+(q+1+t)) < (2*q+1+1)*(m-1+2) := by
      rw [show m-1+2 = m+1 by omega]
      have id : (2*m)*(q+1+t)+(2*(u/2)+(q+1+t)) =
          (2*m+1)*(q+1) + (2*m+1)*t + 2*(u/2) := by ring
      rw [id,show (2*q+1+1)*(m+1) = (2*m+1)*(q+1) + q+1 by ring]
      omega
    have lb := resource_lower (d := m-1) (k := 2*m) (h := q+1+t) (c := u/2)
      (r := 2*q+1) (by omega) (by omega) (by omega) (by omega) room
    rw [show 2*m-(m-1) = m+1 by omega] at lb
    rw [score_resource]
    exact lb
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · have lo := Enumeration.nonempty 0 (2*q+1) (by omega)
    rw [show score 0 q = 2*q+1 by simp [score]; omega]
    exact lo
  · rw [show 2*1 = 2 by decide,Triangle.two _ (by omega)]
    unfold score
    omega

/-- Exact threshold for improvement of the constructed bound over the
    central capacity, not a claim that the bound is optimal on all DAGs. -/
theorem gain_iff (m q g : Nat) :
    (m+1)*(q+1)+q/2+g ≤ score m q ↔ (2*g - q%2)*(2*m+1) ≤ q := by
  rw [← Nat.le_div_iff_mul_le (by omega : 0 < 2*m+1)]
  have t0 := Nat.zero_le (q/(2*m+1))
  unfold score
  omega

theorem gain_lower (m q g : Nat) (threshold : (2*g - q%2)*(2*m+1) ≤ q) :
    (m+1)*(q+1)+q/2+g ≤ M (2*m) (2*q+1) :=
  ((gain_iff m q g).mpr threshold).trans (all_even_odd m q)

/-- Round the quadratic expression in the closed form to the nearest integer. -/
def rounded (k r : Nat) := r + (k*k*(r+1)+2*(k+1))/(4*(k+1))

theorem score_rounded (m q : Nat) : score m q = rounded (2*m) (2*q+1) := by
  let K := 2*m+1
  let t := q/K
  let u := q%K
  have eq : (2*m+1)*t + u = q := Nat.div_add_mod _ _
  have rem : u < 2*m+1 := Nat.mod_lt q (by omega)
  have small : u%2*(2*K) + 2*(u+1) < 4*K := by
    unfold K
    rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with h|h
    · rw [h,Nat.zero_mul]; omega
    · rw [h,Nat.one_mul]; omega
  have algebra (x y z w : Nat) (a : (2*m+1)*x+y = q) (b : 2*z+w = y) :
      (2*m*(2*m)*(2*q+1+1) + 2*K) + (2*q+1)*(4*K) =
      ((m+1)*(q+1+x)+z)*(4*K) + (w*(2*K) + 2*(y+1)) := by
    unfold K
    rw [← a,← b]
    ring
  have key := algebra t u (u/2) (u%2) eq (Nat.div_add_mod _ _)
  unfold rounded
  rw [Nat.add_comm (2*q+1),← Nat.add_mul_div_right _ _ (by omega : 0 < 4*(2*m+1))]
  rw [score_resource]
  symm
  apply Nat.div_eq_of_lt_le
  · exact key.ge.trans' (Nat.le_add_right _ _)
  · rw [Nat.succ_mul ((m+1)*(q+1+t)+u/2)]
    exact key.trans_lt (Nat.add_lt_add_left small _)

/-- The two branches of the equal-capacity formula, specialized to even k. -/
def closed (k r : Nat) :=
  if k = 0 then r else if k+1 ≤ r+1 then rounded k r else
    r + ((k-1)*Upper.H (r+1) + r)/(r+1)

theorem half_square (a q : Nat) :
    (a * Upper.H (2*q+1+1) + (2*q+1))/(2*q+1+1) = (a*(q+1)+1)/2 := by
  have val : Upper.H (2*q+1+1) = (q+1)*(q+1) := by
    unfold Upper.H
    rw [show (2*q+1+1)*(2*q+1+1) = ((q+1)*(q+1))*4 by ring,
      Nat.mul_div_cancel _ (by decide)]
  rw [val,show 2*q+1+1 = (q+1)*2 by omega,← Nat.div_div_eq_div_mul]
  rw [show a*((q+1)*(q+1))+(2*q+1) = q + (a*(q+1)+1)*(q+1) by ring,
      Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega : q < q+1),
      Nat.zero_add]

theorem score_closed (m q : Nat) : score m q = closed (2*m) (2*q+1) := by
  unfold closed
  split
  · next z =>
    have : m = 0 := by omega
    subst m
    simp [score]
    omega
  split
  · exact score_rounded m q
  rw [half_square,score,Nat.div_eq_of_lt (by omega : q < 2*m+1)]
  have eq : (2*m-1)*(q+1)+(q+1) = 2*m*(q+1) := by
    rw [← Nat.succ_mul,show (2*m-1).succ = 2*m by omega]
  rw [Nat.mul_assoc 2] at eq
  rw [Nat.succ_mul m]
  omega

theorem even_closed (m q : Nat) : closed (2*m) (2*q+1) ≤ M (2*m) (2*q+1) := by
  rw [← score_closed]
  exact all_even_odd m q

/-- The four requested rows. The formula records the gain of the construction;
    an upper bound for all acyclic graphs is a separate assertion. -/
theorem scores (m : Nat) (pos : 0 < m) :
    score m 5 = 6*m+8+(if m ≤ 2 then 1 else 0) ∧
    score m 6 = 7*m+10+(if m ≤ 1 then 1 else 0) ∧
    score m 9 = 10*m+14+(if m = 1 then 2 else if m ≤ 4 then 1 else 0) ∧
    score m 10 = 11*m+16+(if m ≤ 2 then 1 else 0) := by
  have gaps (q : Nat) := And.intro (gain_iff m q 0)
    (And.intro (gain_iff m q 1) (And.intro (gain_iff m q 2) (gain_iff m q 3)))
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨z,a,b,c⟩ := gaps 5
    norm_num at z a b c
    split <;> omega
  · obtain ⟨z,a,b,c⟩ := gaps 6
    norm_num at z a b c
    split <;> omega
  · obtain ⟨z,a,b,c⟩ := gaps 9
    norm_num at z a b c
    split
    · omega
    · split <;> omega
  · obtain ⟨z,a,b,c⟩ := gaps 10
    norm_num at z a b c
    split <;> omega

theorem target_rows (m : Nat) (pos : 0 < m) :
    6*m+8+(if m ≤ 2 then 1 else 0) ≤ M (2*m) 11 ∧
    7*m+10+(if m ≤ 1 then 1 else 0) ≤ M (2*m) 13 ∧
    10*m+14+(if m = 1 then 2 else if m ≤ 4 then 1 else 0) ≤ M (2*m) 19 ∧
    11*m+16+(if m ≤ 2 then 1 else 0) ≤ M (2*m) 21 := by
  obtain ⟨a,b,c,d⟩ := scores m pos
  rw [← a,← b,← c,← d]
  exact ⟨all_even_odd m 5,all_even_odd m 6,all_even_odd m 9,all_even_odd m 10⟩

/-- When this lower bound reaches the existing two-column upper bound,
    both coincide with the unrestricted extremum. -/
theorem hits_upper (m q : Nat) (pos : 0 < m)
    (hit : (2*(2*q/3) - q)*(2*m+1) ≤ q) :
    M (2*m) (2*q+1) = score m q := by
  apply le_antisymm _ (all_even_odd m q)
  rw [← Nat.le_div_iff_mul_le (by omega : 0 < 2*m+1)] at hit
  have up := (Pairing.squeeze (m-1) q).2
  rw [show 2*(m-1)+2 = 2*m by omega] at up
  have identity : (m-1)*(q+1)+(q+1) = m*(q+1) := by
    rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  rw [score,Nat.succ_mul m]
  omega

theorem four_examples : M 4 11 = 21 ∧ M 2 13 = 18 ∧ M 2 19 = 26 ∧ M 4 21 = 39 :=
  ⟨hits_upper 2 5 (by decide) (by decide),hits_upper 1 6 (by decide) (by decide),
    hits_upper 1 9 (by decide) (by decide),hits_upper 2 10 (by decide) (by decide)⟩

#print axioms score_resource
#print axioms all_even_odd
#print axioms gain_iff
#print axioms gain_lower
#print axioms score_rounded
#print axioms half_square
#print axioms score_closed
#print axioms even_closed
#print axioms scores
#print axioms target_rows
#print axioms hits_upper
#print axioms four_examples
end Lower
