import TripleExact

/- A uniform lower bound for arbitrary H. The old support-based ceiling
   is sharp up to H=4, then strictly too small at every H. -/
namespace GlobalBounds
open List HalfFamily TripleSpec TripleExact Maximum MaxAffine
variable {H k : Nat}

theorem blocks (pos : 3 ≤ H) :
    ∃ A B C, Setting H A B C ∧ A.length ≤ B.length ∧ B.length ≤ C.length ∧
      A.length+B.length+C.length = H ∧ A.length = H/3 ∧ A.length+B.length = 2*H/3 := by
  let A := (range H).take (H/3)
  let R := (range H).drop (H/3)
  let B := R.take ((H+1)/3)
  let C := R.drop ((H+1)/3)
  have l : A.length = H/3 := by simp [A];omega
  have m : B.length = (H+1)/3 := by simp [B,R];omega
  have r : C.length = H-H/3-(H+1)/3 := by simp [C,R];omega
  have eq : A ++ B ++ C = range H := by
    rw [append_assoc]
    simp only [A,B,C,R,take_append_drop]
  have s : Setting H A B C :=
    ⟨by rw [eq];exact nodup_range,fun _ h => mem_range.mp (eq ▸ h),
      length_pos_iff.mp (by omega),length_pos_iff.mp (by omega),length_pos_iff.mp (by omega)⟩
  exact ⟨_,_,_,s,by omega,by omega,by omega,l,by omega⟩

theorem balanced (pos : 3 ≤ H) (many : 2 ≤ k) :
    ∃ F, SharpJump.Different (range k) (H+k) F ∧ Excess.Tight (range k) (H+k) F H ∧
      Jump.dropAt (range k) (H+k) F 1 (H-1) =
        (k-1)*(2*H/3) + min (H/3) k - 1 := by
  obtain ⟨A,B,C,s,ab,bc,v,u,w⟩ := blocks pos
  obtain ⟨d,t,_,j⟩ := tagged s ab bc many v
  rw [w,u] at j
  exact ⟨_,d,t,j⟩

theorem lower (pos : 3 ≤ H) (many : 2 ≤ k) :
    (k-1)*(2*H/3) + min (H/3) k - 1 ≤ maximum H k := by
  obtain ⟨F,_,_,j⟩ := balanced pos many
  rw [← j]
  exact (exact_max H k (by omega) many).1 _ _

theorem above (pos : 5 ≤ H) (many : 2 ≤ k) :
    (k-1)*((H+1)/2) < maximum H k := by
  by_cases e : H = 5
  · subst H
    rw [(FiveExact.first_failure many).2]
    change (k-1)*3 < (k-1)*3+1
    omega
  have l := lower (H:=H) (by omega) many
  have t := Nat.mul_le_mul_left (k-1) (show (H+1)/2 ≤ 2*H/3 by omega)
  omega

theorem threshold (pos : 1 ≤ H) (many : 2 ≤ k) :
    (k-1)*((H+1)/2) < maximum H k ↔ 5 ≤ H := by
  refine ⟨fun b => ?_,fun p => above p many⟩
  by_cases l : H < 5
  · rw [(FiveExact.first_failure many).1 H pos l] at b
    omega
  · omega

theorem rate_bounds (pos : 5 ≤ H) :
    2*H/3 ≤ rate H ∧ rate H ≤ H-2 := by
  obtain ⟨u,_,v,_,t,b⟩ := coefficients H (by omega)
  refine ⟨?_,t pos⟩
  have m := b (H+1) (by omega) (by omega)
  have lo := lower (H:=H) (k:=H+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at lo
  rw [Nat.succ_mul] at m
  by_cases l : rate H < 2*H/3
  · have e := Nat.mul_le_mul_left H l
    change H*(rate H + 1) ≤ H*(2*H/3) at e
    rw [Nat.mul_succ] at e
    omega
  · omega

theorem first_six (many : 2 ≤ k) :
    maximum 1 k = k-1 ∧ maximum 2 k = k-1 ∧
    maximum 3 k = 2*k-2 ∧ maximum 4 k = 2*k-2 ∧
    maximum 5 k = 3*k-2 ∧ maximum 6 k = 4*k-3 := by
  have t := (FiveExact.first_failure many).1
  refine ⟨?_,?_,?_,?_,FiveExact.maximum_five many,maximum_six many⟩
  · rw [t 1 (by decide) (by decide)];omega
  · rw [t 2 (by decide) (by decide)];omega
  · rw [t 3 (by decide) (by decide)];omega
  · rw [t 4 (by decide) (by decide)];omega

end GlobalBounds
