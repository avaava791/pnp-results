import Slice.Parity

namespace Slice
variable {n d : Nat} {I : Type}

theorem opposite (a : Word d) :
    total (fun u => 2 * ok (dot a u ^^ false)) +
    total (fun u => 2 * ok (dot a u ^^ true)) = 2^d * 2 := by
  have hh (b : Bool) : 2 * ok (b ^^ false) + 2 * ok (b ^^ true) = 2 := by
    cases b <;> rfl
  rw [← total_add]
  simp only [hh, total_const]

theorem identity_bias (M : Nat) (hp : 0 < M) : Bias (fun v : Word d => v) M := by
  intro a ha b
  have he : iszero a = false := by
    cases h : iszero a
    · rfl
    · exact False.elim (ha ((iszero_iff _).mp h))
  have h := orthogonal a
  have g := opposite a
  simp only [he, Bool.not_false, show ok true = 0 from rfl, Nat.mul_zero, Nat.add_zero] at h
  simp only [dot_comm a, Bool.xor_false, Bool.xor_true] at g
  cases b <;> simp only [dot_comm a, Bool.xor_false, Bool.xor_true] <;> omega

/-- No sampler hypothesis. The identity is enough for mere finite existence,
    though its seed is too long for the intended space bound. -/
theorem affine_unconditional (F : I → Word d → Word n) (hd : n ≤ d)
    (zs : List I) (hne : zs ≠ []) :
    ∃ y : Word n, ∀ (x : I → Word n) (r : I → Nat),
      (∀ z, Certified (F z) (x z) (r z)) →
      (zs.map (fun z => n - (r z + bits (volume n (dist (x z) y))))).sum < zs.length :=
  affine_simultaneous F (fun u => u) (2^(d-n)) (Nat.two_pow_pos _)
    (Nat.pow_sub_mul_pow 2 hd).symm (identity_bias _ (Nat.two_pow_pos _)) zs hne

end Slice
