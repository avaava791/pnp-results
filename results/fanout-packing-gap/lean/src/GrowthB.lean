module
public import Gap
@[expose] public section
namespace Lower
open Upper Enumeration

theorem ratio (p : Nat) (hp : 1 ≤ p) :
    H p * (p+1) ≤ H (p+1) * p := by
  have a : H p * 4 ≤ p*p := Nat.div_mul_le_self _ _
  have b : (p+1)*(p+1) ≤ H (p+1)*4+3 := by unfold H; omega
  have c := Nat.mul_le_mul_right (p+1) a
  have d := Nat.mul_le_mul_right p b
  rw [Nat.mul_right_comm (H p) 4] at c
  rw [Nat.add_mul (H (p+1)*4) 3 p, Nat.mul_right_comm (H (p+1)) 4] at d
  by_cases small : p = 1
  · subst p; decide
  have t : 2*p ≤ p*p := Nat.mul_le_mul_right p (by omega)
  rw [show (p+1)*(p+1)*p = p*p*(p+1)+p*p+p by ring] at d
  omega

theorem ceils (a p : Nat) (hp : 1 ≤ p) :
    (a*H p+(p-1))/p ≤ (a*H (p+1)+p)/(p+1) := by
  let y := (a*H (p+1)+p)/(p+1)
  have ceil : a*H (p+1) ≤ y*(p+1) := by
    have e := (Nat.div_lt_iff_lt_mul (by omega : 0<p+1)).mp
      (show (a*H (p+1)+p)/(p+1) < y+1 by exact Nat.lt_succ_self _)
    rw [Nat.succ_mul] at e
    omega
  have h : a*H p ≤ y*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p+1)
    rw [Nat.mul_assoc a,Nat.mul_right_comm y]
    exact (Nat.mul_le_mul_left a (ratio p hp)).trans
      ((Nat.mul_assoc a (H (p+1)) p).symm.le.trans (Nat.mul_le_mul_right _ ceil))
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  change _ < (y+1)*p
  rw [Nat.succ_mul]
  omega

theorem rising (k r : Nat) : candidate k r + 1 ≤ candidate k (r+1) := by
  unfold candidate
  by_cases z : k = 0
  · simp [z]
  rw [ite_eq_right z,ite_eq_right z]
  by_cases reg : k%2=0 ∧ k ≤ r
  · rw [ite_eq_left reg,ite_eq_left (show k%2=0 ∧ k ≤ r+1 by omega)]
    unfold rounded
    have cmp := Nat.div_le_div_right (c:=4*(k+1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left (k*k) (Nat.le_succ (r+1))) (2*(k+1)))
    rw [Nat.succ_eq_add_one] at cmp
    omega
  rw [ite_eq_right reg]
  split
  · have eq : k = r+1 := by omega
    have lo : (k-1)*H k ≤ H k*k := by rw [Nat.mul_comm (H k)]; exact Nat.mul_le_mul_right _ (by omega)
    have le : ((k-1)*H (r+1)+r)/(r+1) ≤ H k := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul,← eq]
      omega
    have hi : H k ≤ (k*k*(r+1+1)+2*(k+1))/(4*(k+1)) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [← Nat.mul_assoc,← eq]
      exact (Nat.mul_le_mul_right _ (show H k*4 ≤ k*k from Nat.div_mul_le_self _ _)).trans
        (Nat.le_add_right _ _)
    unfold rounded
    omega
  · have := ceils (k-1) (r+1) (by omega)
    rw [Nat.add_sub_cancel] at this
    omega
#print axioms rising
end Lower
