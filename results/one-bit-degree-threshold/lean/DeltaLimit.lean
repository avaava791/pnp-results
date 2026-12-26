import DeltaWeight

/- A quantitative estimate on every sufficiently large integer H.
   Convergence is stated using the cofinal tolerances 1/k, over ℕ.
   No real arithmetic library and no unproved asymptotic lemmas are needed. -/
namespace DeltaLimit
open DeltaDescent DeltaWeight MaxAffine

variable {H L r s n : Nat}

theorem rounding (p : 0 < r) (le : L ≤ H) :
    ∃ m : Nat, H ≤ L + m*r ∧ L + m*r ≤ H+r := by
  refine ⟨(H-L)/r+1,?_⟩
  have lo := Nat.lt_mul_div_succ (H-L) p
  have hi := Nat.div_mul_le_self (H-L) r
  rw [Nat.mul_comm r] at lo
  rw [Nat.succ_mul] at lo ⊢
  omega

theorem transfer (pos : 2 ≤ s) (p : 0 < r) (le : L ≤ H) (budget : s*L ≤ H)
    (estimate : ∀ m, threshold s ((m+1)*r) ≤ rate (L+m*r)) :
    s*(H-rate H) ≤ 2*H := by
  obtain ⟨m,lo,hi⟩ := rounding p le
  by_cases trivial : H = 0
  · simp [trivial]
  have back := LiftRate.backward (by omega : 1 ≤ H) lo
  let W := (m+1)*r
  have bound : W ≤ H + 2*r := by unfold W;rw [Nat.succ_mul];omega
  have t : W-W/s ≤ rate (L+m*r) := estimate m
  have d : H + r ≤ rate H + (L + W/s) := by
    have eq : W = m*r+r := Nat.succ_mul m r
    omega
  have a := Nat.mul_le_mul_left s d
  simp only [Nat.mul_add] at a
  have b := Nat.mul_le_mul_right r pos
  have c := Nat.mul_div_le W s
  rw [Nat.mul_sub]
  omega

theorem quantitative (s H : Nat) (pos : 2 ≤ s) (large : 12*s^4 ≤ H) :
    s*(H-rate H) ≤ 2*H := by
  let n := 3*s^3
  obtain ⟨S,F,hv,lo,hi,floor,cap,good⟩ := found pos (show n = 3*s^3 from rfl)
  have eq : s*(4*n) = 12*s^4 := by
    unfold n
    rw [show 12 = 4*3 from rfl, Nat.pow_succ s 3]
    ac_rfl
  have paid : s * TailMin.solo (3*n) F ≤ H :=
    Nat.le_trans (Nat.mul_le_mul_left s (by omega : TailMin.solo (3*n) F ≤ 4*n))
      (Nat.le_trans (Nat.le_of_eq eq) large)
  have l := Nat.mul_le_mul_right (TailMin.solo (3*n) F) pos
  exact transfer pos (by omega : 0 < S.length) (by omega) paid (lift pos hv lo hi floor good)

def TendsToOne (f : Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ H ≥ N, 0 < H ∧ f H ≤ H ∧ k*(H-f H) < H

theorem modulus (k H : Nat) (kpos : 0 < k) (large : 12*(2*k+1)^4 ≤ H) :
    0 < H ∧ rate H ≤ H ∧ k*(H-rate H) < H := by
  have p : 0 < (2*k+1)^4 := Nat.pow_pos (by omega)
  have h : 0 < H := by omega
  have a := quantitative _ _ (by omega : 2 ≤ 2*k+1) large
  have c := (coefficients H h).2.2.1
  rw [Nat.succ_mul,Nat.mul_assoc] at a
  exact ⟨h,c,by
    by_cases e : H-rate H = 0
    · rw [e,Nat.mul_zero];exact h
    · omega⟩

theorem limit : TendsToOne rate :=
  fun k pos => ⟨12*(2*k+1)^4,fun H h => modulus k H pos h⟩

/-- For every fixed positive inverse gap 1/k and additive constant b,
    the claimed upper bound fails at every sufficiently large H. -/
theorem no_gap (k b : Nat) (pos : 0 < k) :
    ∃ N : Nat, ∀ H ≥ N, k*H + k*b < k*rate H + H := by
  obtain ⟨N,v⟩ := limit (2*k) (by omega)
  refine ⟨max N (2*(k*b)),?_⟩
  intro H big
  obtain ⟨_,le,t⟩ := v H (by omega)
  rw [Nat.mul_assoc,Nat.mul_sub] at t
  omega

#print axioms quantitative
#print axioms limit
#print axioms no_gap

end DeltaLimit
