module
public import Uniform
public import Polynomial
@[expose] public section
namespace Lower
open Upper Enumeration Families
open scoped Classical
noncomputable section

theorem error_bound (k r : Nat) (hr : 0 < r) :
    M k r ≤ candidate k r + (r+1)/4 := by
  apply (Short.major k r hr).trans
  let p := r+1
  let n := k*H p/p
  have pn : n*p ≤ k*H p := Nat.div_mul_le_self _ _
  have hh : H p *4 ≤ p*p := Nat.div_mul_le_self _ _
  have lin : 4*n ≤ k*p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p by unfold p; omega)
    calc
      4*n*p = n*p*4 := by ring
      _ ≤ k*H p*4 := Nat.mul_le_mul_right _ pn
      _ = k*(H p*4) := by ring
      _ ≤ k*(p*p) := Nat.mul_le_mul_left _ hh
      _ = k*p*p := by ring
  change r+n ≤ candidate k r + p/4
  unfold candidate
  split
  · next z => subst k; simp [n]
  split
  · next h =>
    let K := k+1
    have kp : K ≤ p := Nat.succ_le_succ h.2
    have u : K*(4*n) ≤ K*(k*p) := Nat.mul_le_mul_left _ lin
    have v := Nat.mul_le_mul_left K (show p ≤ 4*(p/4)+3 by omega)
    have g : n*(4*K) ≤ (k*k*p+2*K) + (p/4)*(4*K) := by
      rw [show n*(4*K)=K*(4*n) by ring]
      rw [show (k*k*p+2*K) + (p/4)*(4*K) =
        k*k*p+2*K+K*(4*(p/4)) by ring]
      rw [show K*(k*p)=k*k*p+k*p by unfold K; ring] at u
      rw [Nat.mul_add K (4*(p/4)) 3,show K*p=k*p+p by unfold K; ring] at v
      omega
    have z := (Nat.le_div_iff_mul_le (by unfold K; omega : 0<4*K)).mpr g
    rw [Nat.add_mul_div_right _ _ (by unfold K; omega)] at z
    unfold rounded
    change r+n ≤ r+(k*k*p+2*K)/(4*K)+p/4
    omega
  · let t := ((k-1)*H p+r)/p
    have c : (k-1)*H p+r < (t+1)*p := (Nat.div_lt_iff_lt_mul
      (show 0<p by unfold p; omega)).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at c
    have a : (k-1)*H p+H p=k*H p := by
      rw [← Nat.succ_mul,show (k-1).succ=k by omega]
    have e : (k-1)*H p ≤ t*p := by unfold p at *; omega
    have cmp : (n-t)*p ≤ H p := by rw [Nat.sub_mul]; omega
    have d : n-t ≤ p/4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
      apply Nat.le_of_mul_le_mul_right _ (show 0<p by unfold p; omega)
      rw [Nat.mul_right_comm]
      exact (Nat.mul_le_mul_right 4 cmp).trans hh
    change r+n ≤ r+t+p/4
    omega

/-- The number of threshold products needed is independent of k. -/
def corrected (k r : Nat) :=
  candidate k r + ∑ i ∈ Finset.range ((r+1)/4), term k r (candidate k r+i+1)

theorem correction (k r : Nat) (hr : 0 < r) : corrected k r = M k r := by
  have hi := error_bound k r hr
  have lo := uniform k r hr
  let d := M k r - candidate k r
  have hd : d ≤ (r+1)/4 := by unfold d; omega
  have ed : M k r = candidate k r + d := by unfold d; omega
  unfold corrected
  rw [← Nat.add_sub_of_le hd,Finset.sum_range_add]
  have head : (∑ j ∈ Finset.range d, term k r (candidate k r+j+1)) = d := by
    calc
      _ = ∑ _j ∈ Finset.range d, (1 : Nat) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [term_iff _ _ _ hr,ite_eq_left (by omega)]
      _ = _ := by simp
  rw [head,ed,Nat.add_right_inj,Nat.add_eq_left]
  exact Finset.sum_eq_zero fun i _ => by rw [term_iff _ _ _ hr,ite_eq_right (by omega)]

theorem no_gap (k r : Nat) (hr : 0 < r) :
    M k r = candidate k r ↔ term k r (candidate k r+1) = 0 := by
  have := uniform k r hr
  rw [term_iff _ _ _ hr]
  split <;> omega

#print axioms error_bound
#print axioms correction
#print axioms no_gap
end
end Lower
