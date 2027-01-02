module
public import EvenLower
public import Classify
@[expose] public section
namespace Pairing
open Enumeration DAG

theorem squeeze (m q : Nat) :
    (m+2)*(q+1)+q/2 ≤ M (2*m+2) (2*q+1) ∧
    M (2*m+2) (2*q+1) ≤ (2*q+1)+(2*q+3)/3+m*(q+1) := by
  constructor
  · by_cases h : m = 0
    · subst m
      rw [show 2*0+2 = 2 by decide,Triangle.two _ (by omega)]
      omega
    have lb := Lower.even_odd (m+1) q (by omega)
    rw [show 2*(m+1) = 2*m+2 by omega] at lb
    exact lb
  · have up := evenM m (2*q+1) (by omega)
    rwa [show (2*q+1+2)/2 = q+1 by omega] at up

theorem exactSmall (m q : Nat) (small : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4) :
    IsGreatest (Build.spectrum (2*m+2) (2*q+1)) ((m+2)*(q+1)+q/2) := by
  obtain ⟨lo,hi⟩ := squeeze m q
  have eq : M (2*m+2) (2*q+1) = (m+2)*(q+1)+q/2 := by
    rw [Nat.add_mul] at lo ⊢
    omega
  rw [← eq]
  exact Build.dagMaximum _ _ (by omega)

theorem strictStep (k q : Nat) (hk : 0 < k) (hq : 0 < q) :
    M k (2*q+1) < M (k+1) (2*q+1) := by
  by_cases parity : k%2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+2 := ⟨k/2-1,by omega⟩
    have up := (squeeze m q).2
    rw [show 2*m+2+1=2*(m+1)+1 by omega,Lower.odd_odd,Nat.succ_mul m (q+1)]
    omega
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
    have lo := (squeeze m q).1
    rw [Nat.add_mul] at lo
    rw [Lower.odd_odd,show 2*m+1+1=2*m+2 by omega]
    omega

theorem fifteen (m : Nat) :
    M (2*m+2) 15 = 8*m+19 ∨ M (2*m+2) 15 = 8*m+20 := by
  have h := squeeze m 7
  change _ ≤ M (2*m+2) 15 ∧ M (2*m+2) 15 ≤ _ at h
  omega

theorem targets :
    (M 8 15 = 43 ∨ M 8 15 = 44) ∧
    (M 10 15 = 51 ∨ M 10 15 = 52) ∧
    (M 12 15 = 59 ∨ M 12 15 = 60) :=
  ⟨fifteen 3,fifteen 4,fifteen 5⟩

#print axioms squeeze
#print axioms exactSmall
#print axioms strictStep
#print axioms fifteen
#print axioms targets
end Pairing
