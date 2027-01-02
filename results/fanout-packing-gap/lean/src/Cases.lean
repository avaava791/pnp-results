module
public import Odd
@[expose] public section
namespace Lower
open Enumeration

def Achieve (k d h c r : Nat) : Prop :=
  ∃ G : DAG.Graph, G.shared.card = k ∧ ¬G.Packed (r+1) ∧
    ∀ n < (k-d)*h+c, ¬G.Stop n

/-- At the odd upper bound, a resistant graph necessarily packs r rows:
    otherwise the preceding upper bound yields a strictly cheaper stop. -/
theorem sharp_of_achieve {m d h c r : Nat} (pos : 0 < r)
    (a : Achieve (2*m+1) d h c r)
    (eq : (2*m+1-d)*h+c = m*((r+2)/2)+r) :
    M (2*m+1) r = m*((r+2)/2)+r := by
  apply le_antisymm (Pairing.odd_bound _ _ pos)
  obtain ⟨G,card,no,lb⟩ := a
  rw [eq] at lb
  have yes : G.Packed r := by
    by_contra bad
    have bad' : ¬G.Packed (r-1+1) := by rwa [Nat.sub_add_cancel pos]
    have le := Nat.mul_le_mul_left m (show (r-1+2)/2 ≤ (r+2)/2 by omega)
    exact lb _ (by omega) (Pairing.odd G card bad')
  have cap := G.finite_upper yes no
  rw [card] at cap
  exact le_of_not_gt (fun lt => lb _ lt cap)

variable (build : ∀ k d h c r : Nat, 0 < d → d+2 ≤ k → 0 < h → c ≤ h →
    k*h + (2*c+h) < (r+1)*(d+2) → Achieve k d h c r)

include build in
theorem odd_case (m q : Nat) :
    M (2*m+1) (2*q+1) = m*(q+1)+(2*q+1) := by
  have div : (2*q+1+2)/2 = q+1 := by omega
  by_cases zero : m = 0
  · have ub := Pairing.odd_bound 0 (2*q+1) (by omega)
    have lb := Enumeration.nonempty 1 (2*q+1) (by omega)
    subst m
    simpa using le_antisymm (by simpa using ub : M 1 (2*q+1) ≤ 2*q+1) lb
  have room : (2*m+1)*(q+1)+(2*q+(q+1)) < (2*q+1+1)*(m+2) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_comm,
      Nat.mul_left_comm]
    omega
  have a := build (2*m+1) m (q+1) q (2*q+1) (by omega) (by omega)
    (by omega) (by omega) room
  have bill : (2*m+1-m)*(q+1)+q = m*((2*q+1+2)/2)+(2*q+1) := by
    rw [div,show 2*m+1-m = m+1 by omega,Nat.succ_mul]
    omega
  rw [sharp_of_achieve (by omega) a bill,div]

include build in
theorem three_case (r : Nat) (pos : 0 < r) : M 3 r = (r+2)/2+r := by
  let q := r/2
  by_cases odd : r = 2*q+1
  · have val := odd_case build 1 q
    rw [odd,show (2*q+1+2)/2 = q+1 by omega]
    simpa using val
  have even : r = 2*q := by omega
  have a := build 3 1 (q+1) (q-1) r (by omega) (by omega) (by omega) (by omega) (by omega)
  have bill : (2*1+1-1)*(q+1)+(q-1) = 1*((r+2)/2)+r := by omega
  simpa using sharp_of_achieve (m := 1) pos a bill

#print axioms sharp_of_achieve
#print axioms odd_case
#print axioms three_case
end Lower
