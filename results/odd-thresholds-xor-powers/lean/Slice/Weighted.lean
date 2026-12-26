import Slice.Family

/- Histogram version: only the output map, not the protocol, matters.
   A full slice has 2^n possible outputs. Multiplicities sum to M * 2^n.
   The strict tolerance of one block M permits approximate atom counts. -/
namespace Slice
variable {n : Nat} {I : Type}

theorem total_swap {m : Nat} (g : Word n → Word m → Nat) :
    total (fun x => total (g x)) = total (fun y => total (fun x => g x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih, total_add]

theorem total_scale (f : Word n → Nat) (s : Nat) :
    total (fun x => s * f x) = s * total f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Nat.mul_add]

theorem strict_mass (f g : Word n → Nat)
    (h : ∀ x, f x ≤ g x ∧ (0 < g x → f x < g x)) :
    total f ≤ total g ∧ (0 < total g → total f < total g) := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    have := ih _ _ (fun w => h (.cons false w))
    have := ih _ _ (fun w => h (.cons true w))
    simp only [total]
    omega

/-- Largest k at most the budget with M * (2^k - 1) strictly below w.
    If w = 0, use zero. -/
def credit (M w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if M * 2^(k+1) < w + M then k+1 else credit M w k

theorem credit_spec (M w k : Nat) :
    credit M w k = 0 ∨ M * 2^(credit M w k) < w + M := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih => rw [credit]; split <;> omega

theorem credit_large {M w j k : Nat} (hj : j ≤ k) (h : M * 2^j < w + M) :
    j ≤ credit M w k := by
  induction k with
  | zero => exact hj
  | succ k ih =>
    rw [credit]; split
    · exact hj
    · have hn : j ≠ k + 1 := by intro e; subst j; contradiction
      exact ih (by omega)

def bill (M w : Nat) (x y : Word n) : Nat :=
  credit M w n - bits (volume n (dist x y))

theorem bill_paid (M w : Nat) (x : Word n) :
    M * total (bill M w x) ≤ w ∧ (0 < w → M * total (bill M w x) < w) := by
  rcases credit_spec M w n with hz | h
  · unfold bill; simp [hz, total_const]
  · have hl := leaf_mass x (credit M w n)
    have hm := Nat.mul_le_mul_left M hl
    rw [Nat.mul_succ] at hm
    unfold bill
    omega

def cost (M : Nat) (w : Word n → Nat) (y : Word n) : Nat :=
  total (fun x => bill M (w x) x y)

theorem cost_mass (M : Nat) (hp : 0 < M) (w : Word n → Nat) (hw : total w = M * 2^n) :
    total (cost M w) < 2^n := by
  have h := strict_mass (fun x => M * total (bill M (w x) x)) w
    (fun x => bill_paid M (w x) x)
  have hh := h.2 (by rw [hw]; exact Nat.mul_pos hp (Nat.two_pow_pos _))
  rw [total_scale, total_swap (fun x y => bill M (w x) x y), hw] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem one_le_total (f : Word n → Nat) (x : Word n) : f x ≤ total f := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    cases b
    · exact Nat.le_trans (ih (fun y => f (.cons false y))) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih (fun y => f (.cons true y))) (Nat.le_add_left _ _)

theorem undercharge (M : Nat) (w : Word n → Nat) (x y : Word n) (r : Nat)
    (h : r ≥ n ∨ M * 2^(n-r) < w x + M) :
    n - (r + bits (volume n (dist x y))) ≤ cost M w y := by
  apply Nat.le_trans _ (one_le_total (fun x => bill M (w x) x y) x)
  unfold bill
  rcases h with hn | hm
  · omega
  · have := credit_large (Nat.sub_le n r) hm
    omega

theorem sum_mass (g : I → Word n → Nat) (hg : ∀ z, total (g z) < 2^n) (zs : List I) :
    total (fun y => (zs.map (fun z => g z y)).sum) ≤ (2^n - 1) * zs.length := by
  induction zs with
  | nil => simp [total_const]
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, total_add, List.length_cons, Nat.mul_succ]
    have := hg z
    omega

/-- Simultaneous weighted bound, uniform over every admissible choice of output
    and certificate cost, including choices made after seeing the target. -/
theorem weighted (M : Nat) (hp : 0 < M) (w : I → Word n → Nat)
    (hw : ∀ z, total (w z) = M * 2^n) (zs : List I) (hne : zs ≠ []) :
    ∃ y : Word n, ∀ (x : I → Word n) (r : I → Nat),
      (∀ z, r z ≥ n ∨ M * 2^(n-r z) < w z (x z) + M) →
      (zs.map (fun z => n - (r z + bits (volume n (dist (x z) y))))).sum < zs.length := by
  have h := sum_mass (fun z => cost M (w z)) (fun z => cost_mass M hp (w z) (hw z)) zs
  have hh : (2^n - 1) * zs.length < 2^n * zs.length := by
    have := Nat.two_pow_pos n
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by cases zs <;> simp_all)
  obtain ⟨y, hy⟩ := small_point (Nat.lt_of_le_of_lt h hh)
  refine ⟨y, fun x r hr => Nat.lt_of_le_of_lt ?_ hy⟩
  clear h hh hy hne
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (undercharge M (w z) (x z) y (r z) (hr z)) ih

end Slice
