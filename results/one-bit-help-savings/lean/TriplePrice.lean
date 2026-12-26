import TripleUpper

/- The two one-bit splits give the entire cost curve once the scalar
   cost and the lower bounds for shorter encoders are known. -/
namespace TriplePrice
open Ports TailMin ScalarCost TripleSpec
variable {n : Nat} {A B C : List Nat}

private theorem initial {a d k h N : Nat} (many : 2 ≤ k)
    (cap : a ≤ h) (small : h ≤ N) (mass : N ≤ a+d) :
    h + k*(N-h) ≤ a + k*d := by
  have lo := Nat.mul_le_mul_left k (show N-h+(h-a) ≤ d by omega)
  have gap := Nat.mul_le_mul_right (h-a) (show 1 ≤ k by omega)
  rw [Nat.mul_add] at lo
  rw [Nat.one_mul] at gap
  omega

private theorem longer {a d k s z : Nat} (many : 2 ≤ k)
    (mass : s+z ≤ a+d) (long : s+1 ≤ d) :
    z-1 + k*(s+1) ≤ a + k*d := by
  by_cases pos : 0 < z
  · have m := Nat.mul_le_mul_left (k-1) long
    rw [show k = (k-1)+1 by omega,Nat.succ_mul,Nat.succ_mul]
    omega
  · have m := Nat.mul_le_mul_left k long
    omega

theorem curve (s : Setting n A B C) (ab : A.length ≤ B.length) (bc : B.length ≤ C.length)
    (sz : solo n (q A B C) = A.length+B.length+C.length)
    (lo : ∀ {d a}, One n (q A B C) d a → a < A.length+B.length+C.length →
      A.length+B.length ≤ d ∧ (d = A.length+B.length → C.length+A.length-1 ≤ a))
    (k h : Nat) (many : 2 ≤ k) :
    price n k h (q A B C) =
      if A.length+B.length+C.length ≤ h then A.length+B.length+C.length
      else if h < C.length-1 then h + k*(A.length+B.length+C.length-h)
      else if h < C.length+A.length-1 then C.length-1 + k*(A.length+B.length+1)
      else min (C.length-1 + k*(A.length+B.length+1))
        (C.length+A.length-1 + k*(A.length+B.length)) := by
  have c : C ≠ [] := List.length_pos_iff.mp
    (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr s.a) (Nat.le_trans ab bc))
  by_cases top : A.length+B.length+C.length ≤ h
  · rw [ite_eq_left top,full (by omega) (by omega),sz]
  rw [ite_eq_right top]
  obtain ⟨a,cap,d,_,w,e⟩ := pair n k h (q A B C)
  have mass := bound w
  rw [sz] at mass
  by_cases small : h < C.length-1
  · rw [ite_eq_left small]
    have t := TripleUpper.narrowPartial n s.a s.b c (Nat.le_of_lt small)
    exact Nat.le_antisymm (ScalarCost.iff_le.mpr ⟨h,Nat.le_refl _,_,Nat.le_refl _,t⟩)
      (Nat.le_trans (initial many cap (by omega) mass) (Nat.le_of_eq e))
  rw [ite_eq_right small]
  have first : price n k h (q A B C) ≤ C.length-1 + k*(A.length+B.length+1) :=
    ScalarCost.iff_le.mpr ⟨_,by omega,_,Nat.le_refl _,TripleUpper.narrow n s.a s.b c⟩
  obtain ⟨low,cost⟩ := lo w (by omega)
  by_cases mid : h < C.length + A.length - 1
  · rw [ite_eq_left mid]
    have gt : A.length+B.length+1 ≤ d := by omega
    exact Nat.le_antisymm first (Nat.le_trans (longer many mass gt) (Nat.le_of_eq e))
  rw [ite_eq_right mid]
  have second : price n k h (q A B C) ≤ C.length+A.length-1 + k*(A.length+B.length) :=
    ScalarCost.iff_le.mpr ⟨_,by omega,_,Nat.le_refl _,TripleUpper.wide n s.a s.b c⟩
  refine Nat.le_antisymm (Nat.le_min.mpr ⟨first,second⟩) ?_
  by_cases eq : d = A.length+B.length
  · have ge := cost eq
    rw [eq] at e
    omega
  · have ge := longer many mass (show A.length+B.length+1 ≤ d by omega)
    omega

theorem jump (s : Setting n A B C) (ab : A.length ≤ B.length) (bc : B.length ≤ C.length)
    (sz : solo n (q A B C) = A.length+B.length+C.length)
    (lo : ∀ {d a}, One n (q A B C) d a → a < A.length+B.length+C.length →
      A.length+B.length ≤ d ∧ (d = A.length+B.length → C.length+A.length-1 ≤ a))
    (k : Nat) (many : 2 ≤ k) :
    price n k (A.length+B.length+C.length-1) (q A B C) -
      (A.length+B.length+C.length) = (k-1)*(A.length+B.length)+min A.length k - 1 := by
  have pos := List.length_pos_iff.mpr s.a
  have m := Nat.mul_le_mul_right (A.length+B.length) (show 1 ≤ k by omega)
  rw [Nat.one_mul] at m
  rw [curve s ab bc sz lo k _ many,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.mul_succ,Nat.sub_mul,Nat.one_mul]
  omega

end TriplePrice
