import Slice.Tree

namespace Slice

variable {n : Nat} {K I : Type} [DecidableEq K]

/-- Positive saving against the literal N-bit representation, including the
    number of bits needed to specify the errors inside a Hamming ball. -/
def saving (p : Tree K n) (a : K → Bool) (y : Word n) : Nat :=
  n - (probes a p + bits (volume n (dist (answer a p) y)))

theorem saving_le (p : Tree K n) (a : K → Bool) (y : Word n) :
    saving p a y ≤ gain empty n y p :=
  observed p a empty (by simp [empty]) n y

/-- At one slice, there is no one-bit improvement, even when the oracle is
    chosen after the target word. -/
theorem single_slice (p : Tree K n) :
    ∃ y : Word n, ∀ a : K → Bool,
      n ≤ probes a p + bits (volume n (dist (answer a p) y)) := by
  have h := gain_mass p empty n
  obtain ⟨y, hy⟩ := small_point (m := 1) (f := fun y => gain empty n y p)
    (by simpa only [Nat.mul_one] using h)
  refine ⟨y, fun a => ?_⟩
  have hs := saving_le p a y
  unfold saving at hs
  omega

def pool (f : I → Tree K n) (zs : List I) (y : Word n) : Nat :=
  (zs.map (fun z => gain empty n y (f z))).sum

theorem pool_mass (f : I → Tree K n) (zs : List I) :
    total (pool f zs) ≤ (2^n - 1) * zs.length := by
  induction zs with
  | nil => unfold pool; simp [total_const]
  | cons z zs ih =>
    have h := gain_mass (f z) empty n
    have e : pool f (z::zs) = fun y => gain empty n y (f z) + pool f zs y := by
      funext y; simp [pool]
    rw [e, total_add, List.length_cons, Nat.mul_succ]
    omega

theorem pool_observed (f : I → Tree K n) (zs : List I) (y : Word n) (a : I → K → Bool) :
    (zs.map (fun z => saving (f z) (a z) y)).sum ≤ pool f zs y := by
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (saving_le _ _ _) ih

/-- The same table works across all slices. Repetitions in zs implement
    rational weights. There is no restriction on how answers vary by slice. -/
theorem simultaneous (f : I → Tree K n) (zs : List I) (hne : zs ≠ []) :
    ∃ y : Word n, ∀ a : I → K → Bool,
      (zs.map (fun z => saving (f z) (a z) y)).sum < zs.length := by
  have h := pool_mass f zs
  have hh : (2^n - 1) * zs.length < 2^n * zs.length := by
    have := Nat.two_pow_pos n
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by cases zs <;> simp_all)
  obtain ⟨y, hy⟩ := small_point (Nat.lt_of_le_of_lt h hh)
  exact ⟨y, fun a => Nat.lt_of_le_of_lt (pool_observed f zs y a) hy⟩

end Slice
