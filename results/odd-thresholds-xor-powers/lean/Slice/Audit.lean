import Slice.Interpret

namespace Slice

variable {d r n h : Nat}

/-- The exact cardinality identity for the equations in GlobalCert.
    It does not require any assertion about the output function. -/
theorem flat_size (L : Word d → Word r)
    (ha : ∀ j : Word r, j ≠ zero r → ∃ a : Word d, a ≠ zero d ∧
      ∃ b : Bool, ∀ θ, dot j (L θ) = (dot a θ ^^ b)) :
    2^r * total (fun θ => ok (!iszero (L θ))) = 2^d := by
  let g := fun j θ => 2 * ok (dot j (L θ))
  have jpart (j : Word r) : total (g j) = 2^d + 2^d * ok (!iszero j) := by
    by_cases hz : j = zero r
    · subst j
      have hj := (iszero_iff (zero r)).mpr rfl
      simp only [g, dot_zero, total_const, hj, Bool.not_true, show ok false = 1 from rfl]
      omega
    obtain ⟨a,hne,b,he⟩ := ha j hz
    have hh : iszero j = false := by cases e : iszero j; rfl; exact (hz ((iszero_iff _).mp e)).elim
    have h1 := identity_bias 1 (by decide) a hne false
    have h2 := identity_bias 1 (by decide) a hne true
    have h3 := opposite a
    dsimp only at h1 h2
    simp only [g, he, hh, Bool.not_false, show ok true = 0 from rfl]
    cases b <;> omega
  have cnt (k : Nat) : total (fun j : Word k => ok (!iszero j)) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [total, iszero, Bool.not_false, Bool.true_and, Bool.not_true,
        Bool.false_and, ih, total_const, show ok true = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  have hswap := total_swap g
  have θpart (θ : Word d) : total (fun j => g j θ) = 2^r + 2^r * ok (!iszero (L θ)) :=
    orthogonal (L θ)
  simp only [jpart, θpart, total_add, total_const, total_scale, cnt] at hswap
  rw [Nat.mul_comm (2^r) (2^d)] at hswap
  omega

open scoped Classical

/-- An unstructured table, one shared bit on each of d rows, followed
    by the identity readout. Certifying the entire vector costs d bits. -/
theorem table_lower (x : Word d) (hc : Certified (fun θ => θ) x r) : d ≤ r := by
  obtain ⟨L,hL,ha⟩ := hc
  have h := flat_size L ha
  have ht : total (fun θ => ok (!iszero (L θ))) ≤ 1 := by
    rw [← singleton x]
    apply total_mono
    intro θ
    cases e : iszero (L θ) with
    | false => exact Nat.zero_le _
    | true =>
      have eq := hL θ ((iszero_iff _).mp e)
      change θ = x at eq
      simp [ok, mark, eq]
  have hp := Nat.mul_le_mul_left (2^r) ht
  rw [h, Nat.mul_one] at hp
  exact Nat.le_of_not_lt (fun hl => Nat.not_lt_of_ge hp (Nat.pow_lt_pow_right (by decide) hl))

def xorWord : {k : Nat} → Word k → Word k → Word k
  | 0, _, _ => .nil
  | _+1, .cons a x, .cons b y => .cons (a ^^ b) (xorWord x y)

theorem xor_zero (x y : Word d) : xorWord x y = zero d ↔ x = y := by
  induction x with
  | nil => cases y; simp [xorWord, zero]
  | cons a x ih =>
    cases y with
    | cons b y => cases a <;> cases b <;> simp [zero, xorWord, ih]

theorem dot_xor (j x y : Word d) : dot j (xorWord x y) = (dot j x ^^ dot j y) := by
  induction j with
  | nil => cases x; cases y; rfl
  | cons a j ih =>
    cases x with
    | cons b x =>
      cases y with
      | cons c y =>
        simp only [xorWord, dot, ih]
        cases a <;> cases b <;> cases c <;> cases dot j x <;> cases dot j y <;> rfl

theorem table_sharp (x : Word d) : Certified (fun θ => θ) x d :=
  ⟨fun θ => xorWord θ x, fun θ => (xor_zero θ x).mp,
    fun j hj => ⟨j,hj,dot j x,fun θ => dot_xor j θ x⟩⟩

theorem perfect_excluded (T r : Nat) (hT : 2^(r+2) ≤ T) :
    ¬ T * T < 2^(r+2) * T := Nat.not_lt_of_ge (Nat.mul_le_mul_right T hT)

theorem trivial_region (T r E : Nat) (hp : 0 < T) (hs : T < 2^(r+2)) (he : E ≤ T) :
    sq ((T : Int) - 2*(E : Int)) < 2^(r+2) * T := by
  have ha : ((T : Int) - 2*(E : Int)).natAbs ≤ T := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha ha) (Nat.mul_lt_mul_of_pos_right hs hp)

end Slice
