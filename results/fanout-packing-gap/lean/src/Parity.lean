module
public import Uniform
public import Resolution
public import Summary15
@[expose] public section

namespace Lower
open Enumeration

theorem candidate_score (m q : Nat) :
    candidate (2*m) (2*q+1) = score m q := by
  rw [score_closed]
  simp [candidate,closed]

theorem odd_candidate (m q : Nat) :
    M (2*m+1) (2*q+1) = candidate (2*m+1) (2*q+1) := by
  rw [odd_odd,candidate,ite_eq_right (by omega),
    ite_eq_right (by omega),half_square,Nat.add_sub_cancel,Nat.mul_assoc 2 m]
  omega

theorem candidate_three (r : Nat) (pos : 0 < r) : M 3 r = candidate 3 r := by
  by_cases even : r%2 = 0
  · obtain ⟨q,rfl⟩ : ∃ q, r = 2*q := ⟨r/2,by omega⟩
    have sq : Upper.H (2*q+1) = q*(q+1) := by
      unfold Upper.H
      rw [show (2*q+1)*(2*q+1) = 1+q*(q+1)*4 by ring,
        Nat.add_mul_div_right _ _ (by decide)]
      omega
    have div : (2*(q*(q+1))+2*q)/(2*q+1) = q+1 := by
      apply Nat.div_eq_of_lt_le
      · rw [show (q+1)*(2*q+1) = 2*(q*(q+1)) + q + 1 by ring]
        omega
      · rw [show (q+1+1)*(2*q+1) = 2*(q*(q+1)) + 3*q + 2 by ring]
        omega
    rw [three _ pos,candidate,ite_eq_right (by decide),ite_eq_right (by omega),sq]
    change _ = _ + (2*(q*(q+1))+2*q)/(2*q+1)
    rw [div]
    omega
  obtain ⟨q,rfl⟩ : ∃ q, r = 2*q+1 := ⟨r/2,by omega⟩
  exact odd_candidate 1 q

theorem few_shared (k r : Nat) (pos : 0 < r) (small : k ≤ 3) :
    M k r = candidate k r := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
  · exact Pairing.zeroShared r pos
  · have ub : M 1 r ≤ r := by simpa using Pairing.odd_bound 0 r pos
    have lb := Enumeration.nonempty 1 r pos
    rw [le_antisymm ub lb]
    simp [candidate,Nat.div_eq_of_lt (Nat.lt_succ_self r)]
  · rw [Triangle.two r pos]
    by_cases one : r = 1
    · subst r; decide
    rw [candidate,ite_eq_right (by decide),ite_eq_left (by omega),rounded]
    omega
  · exact candidate_three _ pos

theorem candidate_two (k : Nat) : M k 2 = candidate k 2 := by
  rw [Short.two,candidate]
  split
  · subst k; decide
  split
  · have : k = 2 := by omega
    subst k; decide
  change _ = 2+((k-1)*2+2)/3
  omega

theorem candidate_four (k : Nat) : M k 4 = candidate k 4 := by
  rw [Short.four,candidate]
  split
  · subst k; decide
  split
  · rcases (show k = 2 ∨ k = 4 by omega) with rfl|rfl <;> decide
  rfl

theorem candidate_six (k : Nat) (res : k%7 = 0 ∨ k%7 = 4) :
    M k 6 = candidate k 6 := by
  by_cases zero : k = 0
  · exact few_shared k 6 (by decide) (by omega)
  rw [Short.six _ (by omega) res,candidate,ite_eq_right zero]
  split
  · have : k = 4 := by omega
    subst k; decide
  rfl

/-- Includes each of the unrestricted odd rows 1, 3, 5 and 9, and the
    individual values where the two-column bound meets the construction. -/
theorem odd_row (k q : Nat)
    (hit : k%2 = 1 ∨ (2*(2*q/3)-q)*(k+1) ≤ q) :
    M k (2*q+1) = candidate k (2*q+1) := by
  by_cases small : k ≤ 3
  · exact few_shared _ _ (by omega) small
  by_cases even : k%2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
    rw [candidate_score]
    exact hits_upper m q (by omega) (hit.resolve_left (by omega))
  obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
  exact odd_candidate m q

theorem parity (k r : Nat) (pos : 0 < r)
    (known : k ≤ 3 ∨ (k%2 = 1 ∧ r%2 = 1) ∨
      r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9) :
    M k r = candidate k r := by
  by_cases small : k ≤ 3
  · exact few_shared _ _ pos small
  by_cases even : r%2 = 0
  · rcases (show r = 2 ∨ r = 4 by omega) with rfl|rfl
    · exact candidate_two k
    · exact candidate_four k
  obtain ⟨q,rfl⟩ : ∃ q, r = 2*q+1 := ⟨r/2,by omega⟩
  apply odd_row
  by_cases odd : k%2 = 1
  · exact Or.inl odd
  exact Or.inr (by rw [show 2*(2*q/3)-q=0 by omega,Nat.zero_mul];omega)

/-- The candidate agrees with the formula used for the earlier r = 15
    experiments. This identity alone does not discharge FrontSeven. -/
theorem candidate_fifteen (k : Nat) : candidate k 15 = Pairing.value15 k := by
  by_cases zero : k = 0
  · subst k; rfl
  by_cases even : k%2 = 0
  · by_cases small : k ≤ 6
    · rcases (show k = 2 ∨ k = 4 ∨ k = 6 by omega) with rfl|rfl|rfl <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
    have eq : candidate (2*m) 15 = score m 7 := candidate_score m 7
    rw [eq,score,Nat.div_eq_of_lt (by omega : 7 < 2*m+1),
      Pairing.value15,ite_eq_right zero,ite_eq_right (by omega)]
    omega
  obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
  have eq : M (2*m+1) 15 = candidate (2*m+1) 15 := odd_candidate m 7
  rw [← eq,Pairing.value15,ite_eq_right zero,ite_eq_right (by omega)]
  have val : M (2*m+1) 15 = m*8+15 := odd_odd m 7
  omega

/-- Numerical upper bounds available without a finite search.
    A positive whole average permits a strict improvement under the indicated
    size hypothesis. The second term uses the two-column induction. -/
def cap (k r : Nat) : Nat :=
  let p := r+1
  let u := k * Upper.H p / p
  let first := if 0 < k ∧ p < Upper.H p ∧ k * Upper.H p = p*u then r-1+u else r+u
  let pairs := if k = 0 then r else if k%2 = 0 then
      r + (r+2)/3 + (k/2-1)*((r+2)/2)
    else (k/2)*((r+2)/2)+r
  min first pairs

theorem cap_bound (k r : Nat) (pos : 0 < r) : M k r ≤ cap k r := by
  unfold cap
  dsimp only
  apply le_min
  · split
    · next a => exact Short.reduced k r _ pos a.2.1 a.1 a.2.2
    · exact Short.major k r pos
  split
  · subst k; exact (Pairing.zeroShared _ pos).le
  split
  · have ub := Pairing.evenM (k/2-1) r pos
    rwa [show 2*(k/2-1)+2=k by omega] at ub
  · have ub := Pairing.odd_bound (k/2) r pos
    rwa [show 2*(k/2)+1=k by omega] at ub

/-- Sufficient region only. All tests use k and r; none assumes the target
    equality or a later finite-search certificate. -/
def established (k r : Nat) : Prop :=
  (k ≤ 3 ∨ (k%2 = 1 ∧ r%2 = 1) ∨
    r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9) ∨
  (r = 6 ∧ (k%7 = 0 ∨ k%7 = 4)) ∨
  (r%2 = 1 ∧ (2*(2*(r/2)/3)-r/2)*(k+1) ≤ r/2) ∨
  cap k r ≤ candidate k r

instance (k r : Nat) : Decidable (established k r) := by
  unfold established
  infer_instance

theorem resolved (k r : Nat) (pos : 0 < r) (h : established k r) :
    M k r = candidate k r := by
  rcases h with basic|⟨rfl,res⟩|⟨odd,hit⟩|le
  · exact parity k r pos basic
  · exact candidate_six k res
  · rw [show r = 2*(r/2)+1 by omega]
    exact odd_row _ _ (Or.inr hit)
  · exact le_antisymm ((cap_bound k r pos).trans le) (uniform k r pos)

theorem resolved_dag (k r : Nat) (pos : 0 < r) (h : established k r) :
    IsGreatest (Build.spectrum k r) (candidate k r) := by
  rw [← resolved k r pos h]
  exact Build.dagMaximum k r pos

theorem resolved_examples : M 4 11 = candidate 4 11 ∧ M 4 21 = candidate 4 21 ∧
    M 4 15 = candidate 4 15 ∧ M 6 15 = candidate 6 15 :=
  ⟨resolved _ _ (by decide) (by decide),resolved _ _ (by decide) (by decide),
    resolved _ _ (by decide) (by decide),resolved _ _ (by decide) (by decide)⟩

#print axioms candidate_score
#print axioms odd_candidate
#print axioms candidate_three
#print axioms few_shared
#print axioms candidate_two
#print axioms candidate_four
#print axioms candidate_six
#print axioms odd_row
#print axioms parity
#print axioms candidate_fifteen
#print axioms cap_bound
#print axioms resolved
#print axioms resolved_dag
#print axioms resolved_examples
end Lower
