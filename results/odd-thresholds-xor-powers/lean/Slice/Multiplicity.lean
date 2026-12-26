import Std

/-!
Counting residual types via affine sections. Geometric input to the final
result is the inequality on the number of distinct lifts at each width.
The summation, sharp exponent and absolute factor are proved below.
-/
namespace Slice.Multiplicity

theorem sum_bound (xs : List Nat) (f g : Nat → Nat) (a : Nat)
    (h : ∀ x ∈ xs, f x ≤ a * g x) :
    (xs.map f).sum ≤ a * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sum_scaled (xs : List Nat) (f g : Nat → Nat) (a : Nat)
    (h : ∀ x ∈ xs, f x = a * g x) :
    (xs.map f).sum = a * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

/-- m is half of the two-copy optimum, c is the codimension of the
original eligible projection, and the residual width is 2*(m-c). -/
def term (m c : Nat) := 2 ^ (c * (2 * (m - c) + 1))

def series (m : Nat) := ((List.range (m+1)).map (term m)).sum

def peak (m : Nat) := (2*m+1)^2 / 8

theorem interior (m c : Nat) (h : c ≤ m) :
    term (m+2) (c+1) = 2 ^ (2*m+3) * term m c := by
  unfold term
  rw [← Nat.pow_add,show m+2-(c+1) = m-c+1 by omega]
  have e : m = c + (m-c) := by omega
  congr 1
  conv => rhs; lhs; rw [e]
  grind

theorem series_step (m : Nat) :
    series (m+2) = 1 + 2 ^ (2*m+3) * series m + 2 ^ (m+2) := by
  unfold series
  rw [List.range_succ,List.map_append,List.sum_append,
      List.range_succ_eq_map (n:=m+1),List.map_cons,List.sum_cons,List.map_map]
  have h := sum_scaled (List.range (m+1)) (term (m+2) ∘ Nat.succ)
    (term m) (2 ^ (2*m+3)) (by
      intro c hc
      have := List.mem_range.mp hc
      exact interior m c (by omega))
  rw [h]
  simp [term]

theorem peak_step (m : Nat) : peak (m+2) = peak m + (2*m+3) := by
  unfold peak
  rw [show (2*(m+2)+1)^2 = (2*m+1)^2 + 8*(2*m+3) by grind,
      Nat.add_mul_div_left _ _ (by decide)]

theorem slack (m : Nat) : 2^(m+2) + 2 ≤ 2^(2*m+3) := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ m+2 by omega)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m+2+1 ≤ 2*m+3 by omega)
  rw [Nat.pow_one] at a
  rw [Nat.pow_succ] at b
  omega

theorem sum_step (m : Nat) (h : series m + 1 ≤ 2 * 2^(peak m)) :
    series (m+2) + 1 ≤ 2 * 2^(peak (m+2)) := by
  have h' := Nat.mul_le_mul_left (2^(2*m+3)) h
  rw [series_step,peak_step,Nat.pow_add 2 (peak m) (2*m+3)]
  have hs := slack m
  calc
    _ ≤ 2^(2*m+3) * (series m + 1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    _ ≤ _ := Nat.le_trans h' (by rw [Nat.mul_comm (2^(2*m+3)),Nat.mul_assoc]; exact Nat.le_refl _)

theorem series_bound (m : Nat) : series m + 1 ≤ 2 * 2^(peak m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ l => exact sum_step l (ih l (by omega))

/-- Each type has many lifts to affine flats of its own residual width. -/
def liftBound (d alpha : Nat) (count : Nat → Nat) :=
  ∀ c, 2*c ≤ alpha →
    let r := alpha - 2*c
    let u := d - alpha + c
    count c * 2^((r+1)*u) ≤ 4 * 2^((r+1)*(d-r))

theorem one_width (d m c : Nat) (count : Nat → Nat) (hd : 2*m ≤ d)
    (hl : liftBound d (2*m) count) (hc : c ≤ m) :
    count c ≤ 4 * term m c := by
  have he := hl c (by omega)
  dsimp only at he
  let r := 2*m-2*c
  let u := d-2*m+c
  have eq : (r+1)*(d-r) = c*(2*(m-c)+1) + (r+1)*u := by
    rw [show d-r = c+u by unfold r u; omega,show 2*(m-c) = r by unfold r; omega,
      Nat.mul_add,Nat.mul_comm (r+1) c]
  change count c * 2^((r+1)*u) ≤ 4 * 2^((r+1)*(d-r)) at he
  rw [eq,Nat.pow_add,← Nat.mul_assoc] at he
  exact Nat.le_of_mul_le_mul_right he (Nat.pow_pos (by decide))

/-- The exponent bound in terms of the actual two-copy optimum.
The hypotheses give only the lift inequality at each codimension and
an upper bound on the length by the total number of residual types. -/
theorem first_odd_ceiling (d alpha L : Nat) (count : Nat → Nat)
    (hd : alpha ≤ d) (even : alpha % 2 = 0) (hl : liftBound d alpha count)
    (hn : L ≤ ((List.range (alpha/2+1)).map count).sum) :
    L < 8 * 2 ^ ((alpha+1)^2 / 8) := by
  let m := alpha / 2
  have hm : alpha = 2*m := by unfold m; omega
  rw [hm] at hd hl
  have hb : L ≤ 4 * series m := by
    apply Nat.le_trans hn
    apply sum_bound
    intro c hc
    exact one_width d m c count hd hl (Nat.le_of_lt_succ (List.mem_range.mp hc))
  conv => rhs; rw [hm]
  change L < 8 * 2^(peak m)
  have hs := series_bound m
  omega

theorem width_ceiling (d alpha L : Nat) (count : Nat → Nat)
    (hd : alpha ≤ d) (even : alpha % 2 = 0) (hl : liftBound d alpha count)
    (hn : L ≤ ((List.range (alpha/2+1)).map count).sum) :
    L < 8 * 2 ^ ((d+1)^2 / 8) := by
  have h' : (alpha+1)^2 ≤ (d+1)^2 := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.lt_of_lt_of_le (first_odd_ceiling d alpha L count hd even hl hn)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

end Slice.Multiplicity
