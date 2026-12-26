import Slice.Weighted

namespace Slice
variable {n m r d : Nat} {I : Type}

def zero : (s : Nat) → Word s
  | 0 => .nil
  | s+1 => .cons false (zero s)

def dot : {s : Nat} → Word s → Word s → Bool
  | 0, _, _ => false
  | _+1, .cons a x, .cons b y => (a && b) ^^ dot x y

theorem dot_zero (v : Word r) : dot (zero r) v = false := by
  induction v <;> simp_all [dot, zero]

theorem dot_comm (x y : Word r) : dot x y = dot y x := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih => cases y; simp only [dot, ih, Bool.and_comm b]; try rfl

def iszero : {s : Nat} → Word s → Bool
  | 0, _ => true
  | _+1, .cons b x => !b && iszero x

theorem iszero_iff (v : Word r) : iszero v = true ↔ v = zero r := by
  induction v with
  | nil => simp [iszero, zero]
  | cons b v ih => cases b <;> simp [zero, iszero, ih]

def ok (b : Bool) : Nat := if b then 0 else 1

theorem orthogonal (v : Word r) :
    total (fun j => 2 * ok (dot j v)) = 2^r + 2^r * ok (!iszero v) := by
  induction v with
  | nil => rfl
  | @cons r b v ih =>
    cases b
    · simp only [total, dot, Bool.and_false, Bool.false_xor, iszero, Bool.not_false,
        Bool.true_and, ih, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
      omega
    · have h (b : Bool) : 2 * ok b + 2 * ok (!b) = 2 := by cases b <;> rfl
      simp only [total, dot, Bool.and_true, Bool.false_xor, Bool.true_xor,
        iszero, Bool.not_true, Bool.false_and, Bool.not_false]
      rw [← total_add]
      simp only [h, total_const, Nat.pow_succ, show ok true = 0 from rfl,
        Nat.mul_zero, Nat.add_zero]

/-- Every nonconstant affine bit has an imbalance strictly less than M.
    The two constants b test both directions. -/
def Bias (G : Word m → Word d) (M : Nat) : Prop :=
  ∀ (a : Word d), a ≠ zero d → ∀ b : Bool,
    2^m < total (fun u => 2 * ok (dot a (G u) ^^ b)) + M

/-- The syndrome consists of r affine tests. Each nonempty XOR of tests
    must have nonzero linear part. The whole output is fixed at syndrome 0. -/
def Certified (F : Word d → Word n) (x : Word n) (r : Nat) : Prop :=
  ∃ L : Word d → Word r,
    (∀ θ, L θ = zero r → F θ = x) ∧
    ∀ j : Word r, j ≠ zero r → ∃ a : Word d, a ≠ zero d ∧
      ∃ b : Bool, ∀ θ, dot j (L θ) = (dot a θ ^^ b)

/-- A one-sided Fourier bound from a short sample to a whole syndrome. -/
theorem syndrome_hits (v : Word m → Word r) (M : Nat) (hp : 0 < M)
    (h : ∀ j : Word r, j ≠ zero r → 2^m < total (fun u => 2 * ok (dot j (v u))) + M) :
    2^m < (total (fun u => ok (!iszero (v u))) + M) * 2^r := by
  let g := fun j u => 2 * ok (dot j (v u))
  have ha : ∀ j, 2^m + (2^m * ok (!iszero j)) < total (g j) + M := by
    intro j
    cases e : iszero j with
    | false => simpa [ok, g] using h j (by simp [← iszero_iff, e])
    | true =>
      rw [(iszero_iff j).mp e]
      simp only [g, dot_zero, total_const, Bool.not_true, show ok false = 1 from rfl]
      omega
  have hs := total_mono (fun j => show 2^m + 2^m * ok (!iszero j) + 1 ≤ total (g j) + M from ha j)
  rw [total_add, total_add, total_const, total_scale, total_const, total_add,
    total_swap g, total_const] at hs
  have hid : total (fun j : Word r => ok (!iszero j)) = 1 := by
    have hz (t : Nat) : total (fun j : Word t => ok (!iszero j)) = 1 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [total, iszero, Bool.not_false, Bool.true_and, Bool.not_true,
          Bool.false_and, ih, total_const, show ok true = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    exact hz _
  have orth (u : Word m) : total (fun j => g j u) = 2^r + 2^r * ok (!iszero (v u)) :=
    orthogonal (v u)
  rw [hid] at hs
  simp only [orth, total_add, total_const, total_scale] at hs
  rw [Nat.add_mul, Nat.mul_comm _ (2^r), Nat.mul_comm M]
  rw [Nat.mul_comm (2^m) (2^r)] at hs
  have := Nat.two_pow_pos r
  omega


open scoped Classical

noncomputable def countOut (p : Word m → Word n) (x : Word n) : Nat :=
  total (fun u => mark (p u = x))

theorem singleton (x : Word n) : total (fun y => mark (x = y)) = 1 := by
  induction x with
  | nil => simp [total, mark]
  | cons b x ih =>
    have hz : mark False = 0 := rfl
    cases b <;>
      simp only [total, Word.cons.injEq, Bool.true_eq_false, Bool.false_eq_true,
        true_and, false_and, hz, total_const, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
        ih]

theorem mass_count (p : Word m → Word n) : total (countOut p) = 2^m := by
  unfold countOut
  rw [total_swap (fun x u => mark (p u = x))]
  simp only [singleton, total_const, Nat.mul_one]

theorem covers (F : Word d → Word n) (G : Word m → Word d) (M : Nat)
    (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M)
    (x : Word n) (hc : Certified F x r) :
    r ≥ n ∨ M * 2^(n-r) < countOut (fun u => F (G u)) x + M := by
  by_cases hr : r ≥ n
  · exact .inl hr
  right
  obtain ⟨L, hL, ha⟩ := hc
  have hs := syndrome_hits (fun u => L (G u)) M hp (by
    intro j hj
    obtain ⟨a, hne, b, he⟩ := ha j hj
    simp only [he]
    exact hb a hne b)
  have hcounts : total (fun u => ok (!iszero (L (G u)))) ≤
      countOut (fun u => F (G u)) x := by
    apply total_mono
    intro u
    cases hz : iszero (L (G u)) with
    | false => exact Nat.zero_le _
    | true =>
      have he := hL (G u) ((iszero_iff _).mp hz)
      simp [ok, mark, he]
  apply Nat.lt_of_mul_lt_mul_right (a := 2^r)
  rw [Nat.mul_assoc, Nat.pow_sub_mul_pow 2 (by omega), ← hsize]
  exact Nat.lt_of_lt_of_le hs (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcounts _))

/-- All output maps share one target. Given a sampler with the displayed
    imbalance bound, no efficiency assumption is needed in this finite lemma. -/
theorem affine_simultaneous (F : I → Word d → Word n) (G : Word m → Word d)
    (M : Nat) (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M)
    (zs : List I) (hne : zs ≠ []) :
    ∃ y : Word n, ∀ (x : I → Word n) (r : I → Nat),
      (∀ z, Certified (F z) (x z) (r z)) →
      (zs.map (fun z => n - (r z + bits (volume n (dist (x z) y))))).sum < zs.length := by
  obtain ⟨y, hy⟩ := weighted M hp (fun z => countOut (fun u => F z (G u)))
    (fun _ => (mass_count _).trans hsize) zs hne
  exact ⟨y, fun x r h => hy x r (fun z => covers (F z) G M hp hsize hb _ (h z))⟩

end Slice
