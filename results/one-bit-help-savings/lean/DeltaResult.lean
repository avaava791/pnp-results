import DeltaLimit
import DeltaJump

/- User-facing statements in terms of ordinary circuit cost, the fee
   with one extra signal, and the shared-budget drop. -/
namespace DeltaResult
open MaxAffine Maximum TailMin HalfFamily List

/-- Explicit big-O statement with no fractional powers or hidden threshold. -/
theorem fourth (H : Nat) (pos : 1 ≤ H) :
    (H-rate H)^4 < 972*H^3 := by
  let g := H-rate H
  by_cases zero : g = 0
  · have nz : 0 < H^3 := Nat.pow_pos pos
    change g^4 < _
    rw [zero];omega
  have gp : 0 < g := by omega
  have le : g ≤ H := Nat.sub_le _ _
  let s := 2*H/g + 1
  have sp : 2 ≤ s := Nat.succ_le_succ (Nat.div_pos (by omega) gp)
  have low : 2*H < s*g := by
    rw [Nat.mul_comm s g];exact Nat.lt_mul_div_succ _ gp
  have up : s*g ≤ 3*H := by
    unfold s;rw [Nat.succ_mul];have := Nat.div_mul_le_self (2*H) g;omega
  have short : H < 12*s^4 := Nat.lt_of_not_ge fun large =>
    Nat.not_le_of_lt low (DeltaLimit.quantitative s H sp large)
  have start := Nat.mul_lt_mul_of_pos_right short (Nat.pow_pos (n:=4) gp)
  have bound := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left up 4)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc 12,← Nat.mul_assoc 12 (3^4)] at bound
  have chain := Nat.lt_of_lt_of_le start bound
  have e : 12*3^4*H^4 = H*(972*H^3) := by
    rw [show 12*3^4 = 972 from rfl,Nat.pow_succ H 3];ac_rfl
  rw [e] at chain
  exact Nat.lt_of_mul_lt_mul_left chain

/-- The quantifier order is over all signals, whether or not they
    occur inside any minimum implementation of the chosen target. -/
theorem witness (H : Nat) (pos : 1 ≤ H) :
    ∃ q : Bits → Bool, solo (H+1) q = H ∧
      ∀ E, solo (H+1) E < H → (H-fee (H+1) E q)^4 < 972*H^3 := by
  obtain ⟨q,size,all⟩ := (LimitRate.minimax pos).2
  exact ⟨q,size,fun E h => Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_left (Nat.sub_le_sub_left (all E h) H) _) (fourth H pos)⟩

theorem direct (k : Nat) (pos : 0 < k) :
    ∃ N : Nat, ∀ H ≥ N, ∃ q : Bits → Bool, solo (H+1) q = H ∧
      ∀ E, solo (H+1) E < H → k*(H-fee (H+1) E q) < H := by
  obtain ⟨N,h⟩ := DeltaLimit.limit k pos
  refine ⟨N,fun H large => ?_⟩
  obtain ⟨p,_,b⟩ := h H large
  obtain ⟨q,size,all⟩ := (LimitRate.minimax p).2
  exact ⟨q,size,fun E l => Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (all E l) H)) b⟩

theorem uniform (r : Nat) (pos : 0 < r) :
    ∃ N : Nat, ∀ H ≥ N, ∀ k ≥ 2,
      maximum H k ≤ (k-1)*H ∧ r*((k-1)*H - maximum H k) < (k-1)*H := by
  obtain ⟨N,h⟩ := DeltaLimit.limit r pos
  refine ⟨N,fun H large k many => ?_⟩
  obtain ⟨p,_,b⟩ := h H large
  refine ⟨(DeltaJump.sandwich H k p many).2,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left r (DeltaJump.deficit H k p many))
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left b (by omega)

theorem distinct_outputs (r : Nat) (pos : 0 < r) :
    ∃ N : Nat, ∀ H ≥ N, ∀ k ≥ 2,
      ∃ F, SharpJump.Different (range k) (H+1+k) F ∧
        Excess.Tight (range k) (H+1+k) F H ∧
        r*((k-1)*H - Jump.dropAt (range k) (H+1+k) F 1 (H-1)) < (k-1)*H := by
  obtain ⟨N,h⟩ := uniform r pos
  refine ⟨N+1,fun H large k many => ?_⟩
  obtain ⟨F,d,c,e⟩ := (Maximum.exact_max H k (by omega) many).2
  exact ⟨F,d,c,by rw [e];exact (h H (by omega) k many).2⟩

/-- Choosing the same scalar function before k is known is enough
    for an asymptotically optimal relative guarantee. -/
theorem common (r : Nat) (pos : 0 < r) :
    ∃ N : Nat, ∀ H ≥ N, ∃ q, solo (H+1) q = H ∧ ∀ k ≥ 2,
      r*((k-1)*H - (ScalarCost.price (H+1) k (H-1) q - H)) < (k-1)*H := by
  obtain ⟨N,h⟩ := DeltaLimit.limit r pos
  refine ⟨N,fun H large => ?_⟩
  obtain ⟨p,_,b⟩ := h H large
  obtain ⟨q,size,all⟩ := DeltaJump.common H p
  refine ⟨q,size,fun k many => ?_⟩
  have e := (all k many).1
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left r (Nat.sub_le_sub_left e _))
  rw [← Nat.mul_sub,Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left b (by omega)

end DeltaResult
