import Std

/-!
Carry tags used in the matrix construction. A tag tests a prefix of ones
followed by a zero and applies one fixed XOR mask. The final all-ones
matrix must have no successor tag.
-/
namespace Slice.Carry

def enabled (x i : Nat) : Prop :=
  x.testBit i = false ∧ ∀ j, j < i → x.testBit j = true

def flip (x i : Nat) := x ^^^ (2^(i+1)-1)

theorem lower_tag {x i : Nat} (h : enabled x (i+1)) : enabled (x/2) i := by
  constructor
  · rw [Nat.testBit_div_two]; exact h.1
  · intro j hj
    rw [Nat.testBit_div_two]
    exact h.2 _ (by omega)

theorem mask_odd (i : Nat) : (2^(i+1)-1)%2 = 1 := by
  rw [Nat.pow_succ]
  have := Nat.pow_pos (by decide : 0 < 2) (n:=i)
  omega

theorem low_bit (x i : Nat) : (flip x i % 2 = 1) ↔ x % 2 = 0 := by
  unfold flip
  rw [Nat.xor_mod_two_eq_one,mask_odd]
  omega

theorem lower_mask (x i : Nat) : flip x (i+1) / 2 = flip (x/2) i := by
  unfold flip
  rw [Nat.xor_div_two]
  have h : (2^(i+1+1)-1)/2 = 2^(i+1)-1 := by rw [Nat.pow_succ]; omega
  rw [h]

theorem increment (x i : Nat) (h : enabled x i) : flip x i = x+1 := by
  induction i generalizing x with
  | zero =>
    have d : flip x 0 / 2 = x/2 := by
      unfold flip
      rw [Nat.xor_div_two,show (2^(0+1)-1)/2 = 0 by decide,Nat.xor_zero]
    have hb := (Nat.mod_two_eq_zero_iff_testBit_zero).mpr h.1
    have := low_bit x 0
    omega
  | succ i ih =>
    have d := lower_mask x i
    have e := ih (x/2) (lower_tag h)
    have hb := (Nat.mod_two_eq_one_iff_testBit_zero).mpr (h.2 0 (by omega))
    have := low_bit x (i+1)
    omega

theorem exclusive {x i j : Nat} (hi : enabled x i) (hj : enabled x j) : i = j := by
  have il : ¬ i < j := by
    intro h
    have := hj.2 _ h
    rw [hi.1] at this
    contradiction
  have jl : ¬ j < i := by
    intro h
    have := hi.2 _ h
    rw [hj.1] at this
    contradiction
  omega

theorem scan (x n : Nat) :
    (∀ j, j < n → x.testBit j = true) ∨ ∃ i, i < n ∧ enabled x i := by
  induction n with
  | zero => left; intro j hj; omega
  | succ n ih =>
    rcases ih with h|⟨i,hi,he⟩
    · cases hbit : x.testBit n
      · right; exact ⟨n,by omega,hbit,h⟩
      · left
        intro j hj
        by_cases hj' : j = n
        · exact hj' ▸ hbit
        · exact h j (by omega)
    · right; exact ⟨i,by omega,he⟩

theorem last {x n : Nat} (hx : x < 2^n) (h : ∀ j, j < n → x.testBit j = true) :
    x = 2^n-1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hj : j < n
  · simp [h j hj,hj]
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ j by omega)
    simp [hj,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx h')]

/-- On an n-bit input the relation defined by the n carry tags is
exactly ordinary succession without wraparound. -/
theorem edge_iff {x n : Nat} (hx : x < 2^n) (y : Nat) :
    (∃ i, i < n ∧ enabled x i ∧ flip x i = y) ↔ x+1 < 2^n ∧ y = x+1 := by
  constructor
  · rintro ⟨i,hi,h,rfl⟩
    rw [increment x i h]
    have hn : x ≠ 2^n-1 := by
      intro e
      have v := h.1
      rw [e,Nat.testBit_two_pow_sub_one] at v
      simp [hi] at v
    exact ⟨by omega,rfl⟩
  · rintro ⟨h,rfl⟩
    rcases scan x n with hold|⟨i,hi,he⟩
    · have := last hx hold; omega
    · exact ⟨i,hi,he,increment x i he⟩

end Slice.Carry
