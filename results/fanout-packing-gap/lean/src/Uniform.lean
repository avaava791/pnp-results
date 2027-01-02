module
public import Lower12
public import Central
@[expose] public section
namespace Lower
open Enumeration

/-- A single construction covers both parities of r when k is even and r ≥ k. -/
theorem large (m r : Nat) (hm : 2 ≤ m) (hr : 2*m ≤ r) :
    rounded (2*m) r ≤ M (2*m) r := by
  let K := 2*m+1
  let h := ((m+1)*r+m)/K
  let u := ((m+1)*r+m)%K
  have eq : K*h + u = (m+1)*r+m := Nat.div_add_mod _ _
  have rem : u < K := Nat.mod_lt _ (by unfold K; omega)
  have big : K*m ≤ (m+1)*r+m := by
    have cmp := Nat.mul_le_mul_left (m+1) hr
    unfold K
    rw [show (2*m+1)*m = (m+1)*(2*m)-m by
      have e : (m+1)*(2*m) = (2*m+1)*m+m := by ring
      omega]
    omega
  have mh : m ≤ h := by
    apply (Nat.le_div_iff_mul_le (by unfold K; omega : 0 < K)).mpr
    rwa [Nat.mul_comm]
  have room : (2*m)*h + (2*(u/2)+h) < (r+1)*(m-1+2) := by
    rw [show m-1+2=m+1 by omega,show (r+1)*(m+1) = (m+1)*r+m+1 by ring,
      show (2*m)*h + (2*(u/2)+h) = K*h+2*(u/2) by unfold K; ring]
    omega
  have lb := resource_lower (k:=2*m) (r:=r) (d:=m-1) (h:=h) (c:=u/2)
    (by omega) (by omega) (by omega) (by unfold K at rem; omega) room
  rw [show 2*m-(m-1)=m+1 by omega] at lb
  apply le_trans _ lb
  unfold rounded
  rw [Nat.add_comm r,← Nat.add_mul_div_right _ _ (by omega : 0 < 4*(2*m+1))]
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*(2*m+1))).mpr
  have eq2 : (m+1)*(r+1) = K*h+u+1 := by rw [eq]; ring
  have small : u%2*(2*K) + 2*(u+1) < 4*K := by
    rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with t|t
    · rw [t,Nat.zero_mul]; omega
    · rw [t,Nat.one_mul]; omega
  have key : (2*m*(2*m)*(r+1)+2*K)+r*(4*K)+2*K =
      ((m+1)*h+u/2)*(4*K)+(u%2*(2*K)+2*(u+1))+2*K := by
    calc
      _ = 4*(m+1)*((m+1)*(r+1)) := by unfold K; ring
      _ = _ := by
        rw [eq2]
        generalize he : u/2 = z
        generalize hf : u%2 = w
        have d : u = 2*z+w := by omega
        rw [d]
        unfold K
        ring
  rw [Nat.succ_mul ((m+1)*h+u/2)]
  exact Nat.lt_of_add_lt_add_right (key.trans_lt (Nat.add_lt_add_right (Nat.add_lt_add_left small _) _))

#print axioms large
end Lower

namespace Lower
open Enumeration

def candidate (k r : Nat) :=
  if k = 0 then r else if k%2 = 0 ∧ k ≤ r then rounded k r else
    r + ((k-1)*Upper.H (r+1) + r)/(r+1)

theorem uniform (k r : Nat) (pos : 0 < r) : candidate k r ≤ M k r := by
  unfold candidate
  split
  · exact Enumeration.nonempty _ _ pos
  split
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
    by_cases hm : m = 1
    · subst m
      rw [show 2*1=2 by decide,Triangle.two _ pos]
      unfold rounded
      omega
    exact large _ _ (by omega) (by omega)
  by_cases tiny : k = 1
  · subst k
    simpa [Nat.div_eq_of_lt (Nat.lt_succ_self r)] using Enumeration.nonempty 1 r pos
  by_cases pr : r%2 = 0
  · obtain ⟨q,rfl⟩ : ∃ q, r = 2*q := ⟨r/2,by omega⟩
    have sq : Upper.H (2*q+1) = q*(q+1) := by
      unfold Upper.H
      rw [show (2*q+1)*(2*q+1)=1+q*(q+1)*4 by ring,
        Nat.add_mul_div_right _ _ (by decide)]
      omega
    rw [sq]
    exact Short.central_core _ _ (by omega) (by omega)
  obtain ⟨q,rfl⟩ : ∃ q, r = 2*q+1 := ⟨r/2,by omega⟩
  by_cases pk : k%2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
    have lo := even_closed m q
    unfold closed at lo
    split at lo
    · omega
    split at lo
    · omega
    exact lo
  obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
  rw [odd_odd,half_square,Nat.add_sub_cancel,Nat.mul_assoc 2 m]
  omega

#print axioms uniform
end Lower
