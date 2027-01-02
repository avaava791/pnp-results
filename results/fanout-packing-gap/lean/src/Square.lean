module
public import Sequence

/- The largest product of two nonnegative integers with prescribed sum. -/
@[expose] public section
namespace Upper

def H (j : Nat) := (j*j)/4

theorem product (a b : Nat) : a*b ≤ H (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

theorem square (j : Nat) : 4 * H j ≤ j*j ∧ j*j ≤ 4 * H j + 1 := by
  have forms : ∃ n, j = 2*n ∨ j = 2*n + 1 := by exact ⟨j/2,by omega⟩
  unfold H
  obtain ⟨n,rfl|rfl⟩ := forms
  · have eq : 2*n*(2*n) = 4*(n*n) := by grind
    rw [eq]
    omega
  · have eq : (2*n+1)*(2*n+1) = 4*(n*n+n)+1 := by grind
    rw [eq]
    omega

theorem strict_ratio {h p : Nat} (pos : 0 < h) (lt : h < p) :
    p * H h < h * H p := by
  have a := Nat.mul_le_mul_left p (square h).1
  have b := Nat.mul_le_mul_left h (square p).2
  have big := Nat.mul_le_mul_left (h*p) (show h+1 ≤ p from lt)
  have extra : h < h*p := by
    have := Nat.mul_le_mul_left h (show 2 ≤ p by omega)
    omega
  grind

theorem ratio {h p : Nat} (le : h ≤ p) : p * H h ≤ h * H p := by
  by_cases zero : h = 0
  · subst h; simp [H]
  by_cases eq : h = p
  · subst h; exact Nat.le_refl _
  exact Nat.le_of_lt (strict_ratio (by omega) (by omega))

#print axioms product
#print axioms square
#print axioms strict_ratio
#print axioms ratio

end Upper
