import FiveBridge
import MaskBatch

/- Pack 63 separate 32-bit computations in a single natural number.
   The five shifts only need to be correct at the low bit of each lane. -/
namespace DecodeTwo

def mark : Nat := (2^(63*32)-1)/4294967295

def tile (t : Nat) := t*mark

def fold32 (x : Nat) : Bool :=
  let r := x ||| (x >>> 16)
  let s := r ||| (r >>> 8)
  let t := s ||| (s >>> 4)
  let u := t ||| (t >>> 2)
  let v := u ||| (u >>> 1)
  (v &&& mark) == mark

def lane (t i : Nat) : Nat := (t >>> (32*i)) &&& 4294967295

theorem land (x y i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,Nat.testBit_and,Nat.testBit_shiftRight]
  cases Nat.testBit 4294967295 j <;> simp

theorem lor (x y i : Nat) : lane (x ||| y) i = lane x i ||| lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight]
  cases Nat.testBit 4294967295 j <;> simp

theorem lxor (x y i : Nat) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases Nat.testBit 4294967295 j <;> simp

theorem lane_mod (x i : Nat) : lane x i = x / 2^(32*i) % 4294967296 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane,Nat.shiftRight_eq_div_pow,Nat.testBit_and,
    show 4294967295 = 2^32-1 by decide,Nat.testBit_two_pow_sub_one,
    show 4294967296 = 2^32 by decide,Nat.testBit_mod_two_pow,Bool.and_comm]

theorem lane_bit (x i : Nat) {j : Nat} (h : j < 32) :
    (lane x i).testBit j = x.testBit (32*i+j) := by
  rw [lane,Nat.testBit_and,Nat.testBit_shiftRight,
    show 4294967295 = 2^32-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true h,Bool.and_true]

private def copies : Nat → Nat
  | 0 => 0
  | n+1 => 4294967296 * copies n + 1

set_option maxRecDepth 4096 in
private theorem copies_mark : copies 63 = mark := by decide +kernel

private theorem repeat_lane {t : Nat} (a : t < 4294967296) (n i : Nat) (b : i < n) :
    lane (t * copies n) i = t := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [copies,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm t 4294967296]
    cases i with
    | zero =>
      rw [lane_mod,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt a]
    | succ i =>
      rw [lane_mod,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(32*i)),
        ← Nat.div_div_eq_div_mul,show 2^32 = 4294967296 by decide,Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt a,Nat.add_zero,← lane_mod]
      exact ih i (by omega)

theorem tile_lane {t i : Nat} (a : t < 4294967296) (b : i < 63) : lane (tile t) i = t := by
  rw [tile,← copies_mark]
  exact repeat_lane a _ _ b

theorem mark_bit {i : Nat} (b : i < 63) : mark.testBit (32*i) = true := by
  have h := tile_lane (t:=1) (by decide) b
  rw [tile,Nat.one_mul] at h
  rw [← Nat.add_zero (32*i),← lane_bit mark i (show 0<32 by decide),h,Nat.testBit_one_zero]

theorem different {x i : Nat} (h : fold32 x = true) (b : i < 63) : lane x i ≠ 0 := by
  intro zero
  have empty (j : Nat) (lo : 32*i ≤ j) (hi : j < 32*i+32) : x.testBit j = false := by
    rw [← Nat.add_sub_of_le lo,← lane_bit x i (by omega),zero]
    simp
  unfold fold32 at h
  have e := congrArg (fun n : Nat => n.testBit (32*i)) (eq_of_beq h)
  simp (disch := omega) only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    empty,mark_bit b,Bool.false_or,Bool.false_and] at e
  contradiction

end DecodeTwo

