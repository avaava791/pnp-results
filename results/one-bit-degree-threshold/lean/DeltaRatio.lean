import DeltaWeight

/- Use the exact rational t/H in the condition on the missed set. The
   lifted mass is at most H, so rounding the new threshold loses at most t. -/
namespace DeltaRatio
open HalfFamily DeltaCore DeltaDescent TailMin LiftMap LiftWeight MaxAffine DeltaWeight

theorem transfer {n H t : Nat} {S : List Nat} {F : HalfFamily.Bits → Bool}
    (big : 3 ≤ n) (budget : 4*n ≤ H) (small : t < H) (hv : Valid n S)
    (lo : 1 ≤ S.length) (hi : S.length ≤ n) (floor : 4*n ≤ solo (3*n) F + 3)
    (cap : solo (3*n) F + 1 ≤ 4*n)
    (stop : ∀ V, S.length*t < (miss S V).length*H → Robust (3*n) (solo (3*n) F) F V) :
    H - rate H + 1 < 4*n+t := by
  let L := solo (3*n) F
  let m := (H-L)/S.length + 1
  have rounded : H ≤ L + m*S.length ∧ L + m*S.length ≤ H + S.length := by
    have a := Nat.lt_mul_div_succ (H-L) lo
    have b := Nat.div_mul_le_self (H-L) S.length
    rw [Nat.mul_comm S.length, Nat.succ_mul] at a
    unfold m
    rw [Nat.succ_mul]
    omega
  let W := (m+1)*S.length
  have pos : 0 < H := by omega
  have mass : W = m*S.length + S.length := Nat.succ_mul _ _
  have wp : 0 < W := by omega
  have wh : W ≤ H := by omega
  have loss : W*t/H ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_comm t H]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right t wh)
  have lt : W*t/H < W := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_lt_mul_of_pos_left small wp)
  have hard (V : Nat → Bool) (low : cost (3*n) (weights S m) V < W-W*t/H) :
      Robust (3*n) L F V := by
    apply stop
    have vis := Nat.lt_of_le_of_lt (visible hv m V) low
    have size := congrArg (fun j => (m+1)*j) (partition S V)
    rw [Nat.mul_add] at size
    have enough : W*t/H < (m+1)*(miss S V).length := by omega
    have b := (Nat.div_lt_iff_lt_mul pos).mp enough
    unfold W at b
    rw [Nat.mul_assoc,Nat.mul_assoc] at b
    exact Nat.lt_of_mul_lt_mul_left b
  have fit : W ≤ L + m*S.length := by omega
  have claim : W-W*t/H ≤ rate (L+m*S.length) :=
    LiftRate.weighted (weights S m) (by omega) (Nat.le_refl _) (fun i _ => positive S m i)
      (sum_all hv m) hard (Nat.sub_pos_of_lt lt) (Nat.le_trans (Nat.sub_le _ _) fit)
  have back := LiftRate.backward pos rounded.1
  omega

end DeltaRatio
