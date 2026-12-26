import Std

/-!
Explicit parameters and interpolation in the input width of the odd
cycle construction. The geometric and existence arguments enter the final
result through the two assumptions `pad` and `base`.
-/
namespace Slice.Interpolate

/-- The least integer h such that (m+2)^10 ≤ 2^(h-20). -/
def h (m : Nat) := 21 + ((m+2)^10-1).log2
def b (m : Nat) := 2*h m + 2
def width (m : Nat) := 6*(m + b m)
def cap (d : Nat) := 62 + 20*(d+2).log2
def choose (d : Nat) := d/6 - cap d

theorem ceiling (m : Nat) : 2^(h m - 21) < (m+2)^10 ∧ (m+2)^10 ≤ 2^(h m - 20) := by
  have h1 : 2^10 ≤ (m+2)^10 := Nat.pow_le_pow_left (by omega) 10
  have h2 : (m+2)^10 - 1 ≠ 0 := by omega
  have a := (Nat.log2_eq_iff h2).mp rfl
  let k : Nat := ((m+2)^10-1).log2
  change 2^(21+k-21) < (m+2)^10 ∧ (m+2)^10 ≤ 2^(21+k-20)
  rw [show 21+k-21 = k by omega,show 21+k-20=k+1 by omega]
  change 2^k ≤ (m+2)^10-1 ∧ (m+2)^10-1 < 2^(k+1) at a
  omega

theorem parameter_cap (m d : Nat) (le : m ≤ d) : b m ≤ cap d := by
  have e := Nat.pow_lt_pow_left (Nat.lt_of_le_of_lt
    (show m+2 ≤ d+2 by omega) (Nat.lt_log2_self (n:=d+2))) (by decide : 10 ≠ 0)
  rw [← Nat.pow_mul] at e
  have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_trans (ceiling m).1 e)
  unfold cap b
  omega

theorem basic (m : Nat) :
    3 ≤ h m ∧ 2*(h m-1) < m + b m ∧ h m ≤ 2*b m-1 ∧ b m % 2 = 0 := by
  unfold b h
  omega

theorem tag_capacity (m : Nat) : m^2 + 3 ≤ 2^(b m/2) := by
  have h1 : m^2+3 ≤ (m+2)^2 := by grind
  have h2 := Nat.pow_le_pow_right (show 0 < m+2 by omega) (show 2 ≤ 10 by decide)
  have h3 := (ceiling m).2
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h m - 20 ≤ b m / 2 by unfold b; omega)
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

/-- The exponent for the number of bad tests is below the exponent
for the independent random bits per test. -/
theorem probability_exponents (m : Nat) :
    20 * width m * (h m + 1) < 2^(h m - 3) := by
  have h1 := parameter_cap m m (Nat.le_refl _)
  unfold b cap at h1
  have h2 := Nat.log2_le_self (m+2)
  have hw : width m ≤ 366 * (m+2) := by unfold width b; omega
  have ht : h m + 1 ≤ 30 * (m+2) := by omega
  have h3 : 2 ≤ (m+2)^8 := by
    have := Nat.pow_le_pow_right (show 0 < m+2 by omega) (show 1 ≤ 8 by decide)
    rw [Nat.pow_one] at this
    omega
  have h4 : 2 * (m+2)^2 ≤ (m+2)^10 := by
    rw [show 10 = 8+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ h3
  have hc := (ceiling m).2
  calc
    _ ≤ 20 * (366 * (m+2)) * (30 * (m+2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) ht
    _ = 219600 * (m+2)^2 := by grind
    _ < 2^17 * (2 * (m+2)^2) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by omega))
    _ ≤ 2^17 * 2^(h m - 20) := Nat.mul_le_mul_left _ (Nat.le_trans h4 hc)
    _ = 2^(h m - 3) := by rw [← Nat.pow_add,show 17+(h m-20)=h m-3 by unfold h; omega]

theorem coarse (k : Nat) (hk : 16 ≤ k) : 12 * (62 + 20*k + 1) + 2 ≤ 2^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k = 16
    · subst k; decide
    have a := ih (k-1) (by omega) (by omega)
    have eq : 2 ^ k = 2^(k-1)*2 := by rw [← Nat.pow_succ,show (k-1).succ=k by omega]
    omega

theorem selected_width (d : Nat) (hd : 65536 ≤ d) :
    width (choose d) ≤ d ∧
    d ≤ 12 * choose d ∧
    d ≤ 6 * choose d + 6 * cap d + 5 := by
  have h0 : d+2 ≠ 0 := by omega
  have hk := (Nat.le_log2 h0).mpr (show 2^16 ≤ d+2 by omega)
  have ha := (Nat.log2_eq_iff h0).mp rfl
  have hb := Nat.le_trans (coarse _ hk) ha.1
  have hc := parameter_cap (choose d) d (by unfold choose; omega)
  unfold width
  unfold choose at *
  unfold cap at *
  omega

theorem deficit (d : Nat) (hd : 65536 ≤ d) :
    d^2 / 36 ≤ (choose d)^2 + d * (21 + 7*(d+2).log2) := by
  let m := choose d
  let err := 6 * cap d + 5
  have h0 := selected_width d hd
  have h1 : d ≤ 6*m + err := by unfold m err; omega
  have h2 : 6*m ≤ d := by unfold width at h0; unfold m; omega
  have h3 : 2*err ≤ 36 * (21 + 7*(d+2).log2) := by unfold err cap; omega
  have h4 : d^2 ≤ 36*m^2 + d*(2*err) := by
    have l := Nat.mul_le_mul_right d h1
    have r := Nat.mul_le_mul_left (6*m) h1
    have s := Nat.mul_le_mul_right err h2
    grind
  have h5 := Nat.mul_le_mul_left d h3
  have h6 : d^2 ≤ 36 * (m^2 + d * (21 + 7*(d+2).log2)) := by
    calc
      _ ≤ _ := h4
      _ ≤ 36*m^2 + d * (36*(21 + 7*(d+2).log2)) := Nat.add_le_add_left h5 _
      _ = _ := by grind
  change d^2/36 ≤ m^2 + _
  omega

/-- If unused input bits preserve the lower bound and each constructed
width realizes its cycle, this numeric consequence holds for all sufficiently
large widths with an explicit threshold and logarithmic error term. -/
theorem interpolated (M : Nat → Nat) (m₀ : Nat)
    (pad : ∀ x y, x ≤ y → M x ≤ M y)
    (base : ∀ m, m₀ ≤ m → 2^(m^2+1)+1 ≤ M (width m))
    (d : Nat) (hd : 65536 ≤ d) (hd₀ : 12*m₀ ≤ d) :
    2^((choose d)^2+1)+1 ≤ M d ∧ d^2 ≤ 144 * (M d).log2 ∧
    d^2 / 36 ≤ (M d).log2 + d * (21 + 7*(d+2).log2) := by
  have ⟨hw,hc,_⟩ := selected_width d hd
  have a := Nat.le_trans (base (choose d) (by omega)) (pad _ _ hw)
  have pos : 0 < M d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) a
  have b := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr (Nat.le_of_succ_le a)
  have e := deficit d hd
  have g : d^2 ≤ 144 * (choose d)^2 := by
    have := Nat.pow_le_pow_left hc 2
    grind
  omega

end Slice.Interpolate
