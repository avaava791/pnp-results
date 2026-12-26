import TwoMask

/- Pack 1225 separate 16-bit computations in a single natural number.
   The four shifts only need to be correct at the low bit of each lane. -/
namespace Lane

def mark : Nat := (2^(1225*16)-1)/65535

def tile (t : Nat) := t*mark

def fold16 (x : Nat) : Bool :=
  let s := x ||| (x >>> 8)
  let t := s ||| (s >>> 4)
  let u := t ||| (t >>> 2)
  let v := u ||| (u >>> 1)
  (v &&& mark) == mark

def lane (t i : Nat) : Nat := (t >>> (16*i)) &&& 65535

theorem land (x y i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,Nat.testBit_and,Nat.testBit_shiftRight]
  cases Nat.testBit 65535 j <;> simp

theorem lor (x y i : Nat) : lane (x ||| y) i = lane x i ||| lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight]
  cases Nat.testBit 65535 j <;> simp

theorem lxor (x y i : Nat) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases Nat.testBit 65535 j <;> simp

theorem lane_mod (x i : Nat) : lane x i = x / 2^(16*i) % 65536 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane,Nat.shiftRight_eq_div_pow,Nat.testBit_and,
    show 65535 = 2^16-1 by decide,Nat.testBit_two_pow_sub_one,
    show 65536 = 2^16 by decide,Nat.testBit_mod_two_pow,Bool.and_comm]

theorem lane_bit (x i : Nat) {j : Nat} (h : j < 16) :
    (lane x i).testBit j = x.testBit (16*i+j) := by
  rw [lane,Nat.testBit_and,Nat.testBit_shiftRight,
    show 65535 = 2^16-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true h,Bool.and_true]

private def copies : Nat → Nat
  | 0 => 0
  | n+1 => 65536 * copies n + 1

set_option maxRecDepth 4096 in
private theorem copies_mark : copies 1225 = mark := by decide +kernel

private theorem repeat_lane {t : Nat} (a : t < 65536) (n i : Nat) (b : i < n) :
    lane (t * copies n) i = t := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [copies,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm t 65536]
    cases i with
    | zero =>
      rw [lane_mod,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt a]
    | succ i =>
      rw [lane_mod,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(16*i)),
        ← Nat.div_div_eq_div_mul,show 2^16 = 65536 by decide,Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt a,Nat.add_zero,← lane_mod]
      exact ih i (by omega)

theorem tile_lane {t i : Nat} (a : t < 65536) (b : i < 1225) : lane (tile t) i = t := by
  rw [tile,← copies_mark]
  exact repeat_lane a _ _ b

theorem mark_bit {i : Nat} (b : i < 1225) : mark.testBit (16*i) = true := by
  have h := tile_lane (t:=1) (by decide) b
  rw [tile,Nat.one_mul] at h
  rw [← Nat.add_zero (16*i),← lane_bit mark i (show 0<16 by decide),h,Nat.testBit_one_zero]

theorem different {x i : Nat} (h : fold16 x = true) (b : i < 1225) : lane x i ≠ 0 := by
  intro zero
  have empty (j : Nat) (lo : 16*i ≤ j) (hi : j < 16*i+16) : x.testBit j = false := by
    rw [← Nat.add_sub_of_le lo,← lane_bit x i (by omega),zero]
    simp
  unfold fold16 at h
  have e := congrArg (fun n : Nat => n.testBit (16*i)) (eq_of_beq h)
  simp (disch := omega) only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    empty,mark_bit b,Bool.false_or,Bool.false_and] at e
  contradiction

end Lane
