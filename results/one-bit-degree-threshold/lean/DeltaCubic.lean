import DeltaStrict
import DeltaRatio
import DeltaOpt
import DeltaResult

/- A rational choice of the tolerated omission fraction, together with
   a strict cut and just two surviving multipliers, improves the fourth
   power estimate without using the exact encoder conjecture. -/
namespace DeltaCubic
open List HalfFamily Cone TailMin MaxAffine

theorem threshold (H n t : Nat) (big : 3 ≤ n) (budget : 4*n ≤ H)
    (small : t < H) (paid : H^3 ≤ n*t^3) :
    H - rate H + 1 < 4*n + t := by
  obtain ⟨S,F,hv,lo,hi,floor,cap,stop⟩ := DeltaStrict.found big small paid
  exact DeltaRatio.transfer big budget small hv (by omega) hi floor cap stop

/-- A simultaneous family of necessary inequalities for the deficit. -/
theorem cubic (H n : Nat) (pos : 1 ≤ H) (big : 3 ≤ n) :
    n*((H-rate H)+1-4*n)^3 < H^3 := by
  by_cases low : H-rate H+1 ≤ 4*n
  · rw [Nat.sub_eq_zero_of_le low, Nat.zero_pow (by decide : 0 < 3), Nat.mul_zero]
    exact Nat.pow_pos (by omega)
  apply Nat.lt_of_not_ge
  intro fail
  have e := threshold H n _ big (by omega) (by omega) fail
  omega

theorem fourth (H : Nat) (pos : 1 ≤ H) :
    27*(H-rate H)^4 < 1024*H^3 := by
  apply DeltaOpt.optimize H _ pos (Nat.sub_le _ _)
  intro n t big _ _ _ eq
  have h := cubic H n pos big
  rwa [show H-rate H+1-4*n = t by omega] at h

/-- A direct threshold for a relative error strictly below 1/k. -/
theorem modulus (k H : Nat) (large : 1024*k^4 < 27*H) :
    0 < H ∧ rate H ≤ H ∧ k*(H-rate H) < H := by
  have pos : 1 ≤ H := by omega
  refine ⟨pos,(coefficients H pos).2.2.1,?_⟩
  have a := Nat.mul_le_mul_left (k^4) (Nat.le_of_lt (fourth H pos))
  have e : k^4 * (27*(H - rate H)^4) = 27*(k*(H-rate H))^4 := by
    rw [Nat.mul_pow];ac_rfl
  have b := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (n:=3) pos)
  rw [e,← Nat.mul_assoc,Nat.mul_comm (k^4) 1024] at a
  rw [Nat.mul_assoc 27,← Nat.pow_succ'] at b
  have p := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt a b)
  exact Nat.lt_of_not_ge fun h => Nat.not_le_of_lt p (Nat.pow_le_pow_left h 4)

theorem witness (H : Nat) (pos : 1 ≤ H) :
    ∃ q : Bits → Bool, solo (H+1) q = H ∧
      ∀ E, solo (H+1) E < H → 27*(H-fee (H+1) E q)^4 < 1024*H^3 := by
  obtain ⟨q,size,all⟩ := (LimitRate.minimax pos).2
  exact ⟨q,size,fun E h => Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left (Nat.sub_le_sub_left (all E h) H) _))
    (fourth H pos)⟩

theorem circuits (H : Nat) (pos : 1 ≤ H) :
    ∃ C : Circuit, C.gates.length = H ∧
      (∀ A : Circuit, A.gates.length < H →
        ∃ x : List Bool, x.length = H+1 ∧ eval A x [] ≠ eval C x []) ∧
      (∀ E B : Circuit, E.gates.length < H → 1024*H^3 ≤ 27*(H-B.gates.length)^4 →
        ∃ x : List Bool, x.length = H+1 ∧ eval B x [eval E x []] ≠ eval C x []) := by
  obtain ⟨q,size,all⟩ := witness H pos
  obtain ⟨C,l,ok⟩ := solo_optimal (H+1) q
  refine ⟨C,l.trans size,?_,?_⟩
  · intro A small
    apply Classical.byContradiction
    intro no
    have le : solo (H+1) q ≤ A.gates.length := by
      apply solo_le (D:=A)
      intro x hx
      rw [← ok x hx]
      exact Classical.byContradiction fun ne => no ⟨x,(cube_mem _ _).mp hx,ne⟩
    omega
  · intro E B small gain
    apply Classical.byContradiction
    intro no
    let e := fun x => eval E x []
    have bound : fee (H+1) e q ≤ B.gates.length := by
      refine TailMin.iff_le.mp ⟨B,Nat.le_refl _,?_⟩
      intro x hx
      rw [← ok x hx]
      exact Classical.byContradiction fun ne => no ⟨x,(cube_mem _ _).mp hx,ne⟩
    have le : solo (H+1) e ≤ E.gates.length := solo_le (D:=E) (fun _ _ => rfl)
    exact Nat.not_le_of_lt (all e (Nat.lt_of_le_of_lt le small))
      (Nat.le_trans gain (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left
        (Nat.sub_le_sub_left bound H) 4)))

/-- The improved relative error is uniform over the number of outputs. -/
theorem uniform (k H : Nat) (large : 1024*k^4 < 27*H) (j : Nat) (many : 2 ≤ j) :
    Maximum.maximum H j ≤ (j-1)*H ∧
      k*((j-1)*H-Maximum.maximum H j) < (j-1)*H := by
  obtain ⟨pos,_,good⟩ := modulus k H large
  refine ⟨(DeltaJump.sandwich H j pos many).2,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (DeltaJump.deficit H j pos many))
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left good (by omega)

end DeltaCubic
