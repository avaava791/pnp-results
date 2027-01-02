module
public import Laws
public import Strict
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Short
open Enumeration Upper

/-- Uniform lower bound for any positive even packing number. -/
theorem central_core (k q : Nat) (hk : 3 ≤ k) (hq : 1 ≤ q) :
    2*q + ((k-1)*(q*(q+1))+2*q)/(2*q+1) ≤ M k (2*q) := by
  let d := (k*(q+1)-q)/(2*q+1)
  let s := (k*(q+1)-q)%(2*q+1)
  let c := q-(s+1)/2
  have large : 3*(q+1) ≤ k*(q+1) := Nat.mul_le_mul_right _ hk
  have decomp : k*(q+1) = (2*q+1)*d + s + q := by
    have h := Nat.div_add_mod (k*(q+1)-q) (2*q+1)
    change (2*q+1)*d + s = _ at h
    omega
  have remBound : s < 2*q+1 := Nat.mod_lt _ (by omega)
  have dp : 0 < d := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, Nat.mul_zero] at decomp
    omega
  have dl : d+2 ≤ k := by
    have less : k*(q+1) < (k-1)*(2*q+1)+q := by
      have cmp : 2*q ≤ (k-1)*q := Nat.mul_le_mul_right _ (by omega)
      rw [show k*(q+1) = (k-1)*(q+1)+(q+1) by
        rw [← Nat.succ_mul,show (k-1).succ=k by omega]]
      rw [show (k-1)*(2*q+1)=(k-1)*(q+1)+(k-1)*q by ring]
      omega
    by_contra! bad
    have ge := Nat.mul_le_mul_right (2*q+1) (show k-1 ≤ d by omega)
    rw [Nat.mul_comm d] at ge
    omega
  have room : k*(q+1)+(2*c+(q+1)) < (2*q+1)*(d+2) := by
    rw [Nat.mul_add _ d 2]
    unfold c
    omega
  have lower := Lower.resource_lower (d:=d) (h:=q+1) (r:=2*q) dp dl (by omega)
    (show c ≤ q+1 by unfold c; omega) room
  have bill : (k-d)*(q+1)+c = 2*q + (d*q+s/2) := by
    have total : (k-d)*(q+1)+d*(q+1) = k*(q+1) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (show d ≤ k by omega)]
    rw [show (2*q+1)*d=d*(q+1)+d*q by ring] at decomp
    unfold c
    omega
  rw [bill] at lower
  apply le_trans _ lower
  apply Nat.add_le_add_left
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*q+1)).mpr
  have left : (k-1)*(q*(q+1))+q = ((2*q+1)*d + s)*q := by
    have eq : (k-1)*(q+1)+1 = (2*q+1)*d + s := by
      have add : (k-1)*(q+1)+(q+1) = k*(q+1) := by
        rw [← Nat.succ_mul,show (k-1).succ=k by omega]
      omega
    rw [← eq]
    ring
  have cmp := Nat.mul_le_mul_right q (show s ≤ 2*(s/2)+1 by omega)
  rw [Nat.add_mul] at left
  rw [Nat.add_mul,Nat.one_mul] at cmp
  rw [show (d*q + s/2).succ * (2*q+1) =
      (2*q+1)*d*q + 2*(s/2)*q + s/2 + 2*q+1 by rw [Nat.succ_eq_add_one]; ring]
  omega

theorem major (k r : Nat) (pos : 0 < r) :
    M k r ≤ r + k * H (r+1) / (r+1) := by
  obtain ⟨G,size,_,no,_,lb⟩ := Build.sharp k r pos
  have u := G.upper (r+1) no
  rw [size, Nat.add_sub_cancel] at u
  exact le_of_not_gt fun gt => lb _ gt u

theorem reduced (k r b : Nat) (pos : 0 < r) (big : r+1 < H (r+1))
    (ne : 0 < k) (eq : k * H (r+1) = (r+1)*b) :
    M k r ≤ r-1+b := by
  obtain ⟨G,size,_,no,_,lb⟩ := Build.sharp k r pos
  have u := G.strict (p:=r+1) (b:=b) (by omega) big (by omega) (by rwa [size]) no
  rw [show r+1-2 = r-1 by omega] at u
  exact le_of_not_gt fun gt => lb _ gt u

#print axioms central_core
#print axioms major
#print axioms reduced
end Short
