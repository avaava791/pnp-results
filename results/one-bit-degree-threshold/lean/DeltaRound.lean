import DeltaSquare

/- Round at the consecutive products 3*n*(n+1). This keeps the two
   summands 3*n and H/n within three units of one another. -/
namespace DeltaRound
open MaxAffine

private theorem interval (H : Nat) (big : 18 ≤ H) :
    ∃ n : Nat, 3 ≤ n ∧ 3*(n-1)*n ≤ H ∧ H < 3*n*(n+1) := by
  suffices ∀ u : Nat, H < 3*(u+3)*(u+4) →
      ∃ n : Nat, 3 ≤ n ∧ 3*(n-1)*n ≤ H ∧ H < 3*n*(n+1) from
    this H (by
      have a := Nat.mul_le_mul_right (H+4) (show 1 ≤ 3*(H+3) by omega)
      rw [Nat.one_mul] at a
      omega)
  intro u
  induction u with
  | zero => intro h; exact ⟨3,by decide,big,h⟩
  | succ u ih =>
    intro h
    by_cases low : H < 3*(u+3)*(u+4)
    · exact ih low
    · exact ⟨u+4,by omega,Nat.le_of_not_gt low,h⟩

private theorem nearby (a b : Nat) (lo : a ≤ b+3) (hi : b ≤ a+3) :
    (a+b)^2 ≤ 4*a*b+9 := by
  have step (x y : Nat) (l : x ≤ y) (h : y ≤ x+3) : (x+y)^2 ≤ 4*x*y+9 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    have e : (x+(x+d))^2 = 4*x*(x+d)+d^2 := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      rw [Nat.mul_assoc 4 x x,Nat.mul_assoc 4 x d,Nat.mul_comm d x]
      omega
    have bound := Nat.pow_le_pow_left (show d ≤ 3 by omega) 2
    omega
  rcases Nat.le_total a b with l|l
  · exact step a b l hi
  · rw [Nat.add_comm a b,Nat.mul_right_comm 4 a b]
    exact step b a l lo

theorem choose (H : Nat) (big : 18 ≤ H) :
    ∃ n : Nat, 3 ≤ n ∧ 4 ≤ H/n ∧ 3*n ≤ H/n+3 ∧ (3*n+H/n)^2 ≤ 12*H+9 := by
  obtain ⟨n,hn,down,up⟩ := interval H big
  have lo := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr down
  rw [Nat.mul_right_comm 3] at up
  have hi := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr up
  refine ⟨n,hn,by omega,by omega,?_⟩
  have h := nearby (3*n) (H/n) (by omega) (by omega)
  rw [← Nat.mul_assoc 4 3 n,Nat.mul_assoc (4*3)] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.mul_div_le H n)) 9)

theorem bound (H : Nat) : (H-rate H+3)^2 ≤ 12*H+9 := by
  by_cases big : 18 ≤ H
  · obtain ⟨n,hn,hq,_,h⟩ := choose H big
    have step := DeltaSquare.progression n (H/n-2) hn (by omega)
    have upper : H ≤ n*(H/n-2)+3*n-1 := by
      have r := Nat.lt_mul_div_succ H (by omega : 0 < n)
      rw [Nat.mul_add,Nat.mul_one] at r
      rw [Nat.mul_sub]
      omega
    have back := LiftRate.backward (by omega : 1 ≤ H) upper
    rw [Nat.sub_mul,Nat.one_mul] at step
    apply Nat.le_trans _ h
    exact Nat.pow_le_pow_left (by omega) 2
  · have small : ∀ x : Fin 18, (x.val-3*(x.val-2)/4+3)^2 ≤ 12*x.val+9 := by
      decide +kernel
    have q : 3*(H-2)/4 ≤ rate H := by
      by_cases zero : H = 0
      · omega
      · exact LiftRate.quarter (by omega)
    exact Nat.le_trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.sub_le_sub_left q H) 3) 2) (small ⟨H,by omega⟩)

/-- The integer form after cancelling the constant term. -/
theorem quadratic (H : Nat) :
    (H-rate H)*(H-rate H+6) ≤ 12*H := by
  have b := bound H
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add] at b ⊢
  omega

theorem modulus (j H : Nat) (large : 12*j^2 < H+6*j) :
    0 < H ∧ rate H ≤ H ∧ j*(H-rate H) < H := by
  have small : j ≤ j^2 := by
    cases j with
    | zero => decide
    | succ k =>
      rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have pos : 0 < H := by omega
  refine ⟨pos,(coefficients H pos).2.2.1,?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul bad (Nat.add_le_add_right bad (6*j))
  have eq : j*(H-rate H)*(j*(H-rate H)+6*j) = j^2*((H-rate H)*(H-rate H+6)) := by
    rw [Nat.mul_comm 6 j,← Nat.mul_add,Nat.pow_two];ac_rfl
  rw [eq] at h
  have m := Nat.le_trans h (Nat.mul_le_mul_left _ (quadratic H))
  have t : j^2*(12*H) = H*(12*j^2) := by ac_rfl
  rw [t] at m
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left large pos) m

theorem uniform (j H : Nat) (large : 12*j^2 < H+6*j) (k : Nat) (many : 2 ≤ k) :
    Maximum.maximum H k ≤ (k-1)*H ∧
      j*((k-1)*H-Maximum.maximum H k) < (k-1)*H := by
  obtain ⟨pos,_,good⟩ := modulus j H large
  refine ⟨(DeltaJump.sandwich H k pos many).2,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left j (DeltaJump.deficit H k pos many))
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left good (by omega)

theorem ninety (H : Nat) (large : 1141 ≤ H) : 9*H < 10*rate H := by
  have h := modulus 10 H (by omega)
  omega

end DeltaRound
