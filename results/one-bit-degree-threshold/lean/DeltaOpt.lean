import Std

/- Exact integer optimization of the cubic test for the deficit.
   No real-valued extremum or root extraction is needed. -/
namespace DeltaOpt

private theorem tangent (x y : Nat) : 3*x*y^2 ≤ x^3 + 2*y^3 := by
  rcases Nat.le_total y x with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have id : (y+d)^3 + 2*y^3 = 3*(y+d)*y^2 + d^2*(3*y+d) := by grind
    rw [id]
    exact Nat.le_add_right _ _
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have id : x^3 + 2*(x+d)^3 = 3*x*(x+d)^2 + d^2*(3*x+2*d) := by grind
    rw [id]
    exact Nat.le_add_right _ _

private theorem rounded (g k u : Nat) (big : 38 ≤ g)
    (lo : g+2 ≤ k+8) (hi : k ≤ g+2+8) (sum : k+u=2*g+4) :
    g^2 ≤ k*u := by
  obtain ⟨d,small,eq⟩ : ∃ d : Nat, d ≤ 8 ∧ k*u + d^2 = (g+2)^2 := by
    rcases Nat.le_total k (g+2) with h|h
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
      have hu : u = k + 2*d := by omega
      refine ⟨d,by omega,?_⟩
      rw [hu,hd]
      grind
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
      have hu : g+2 = u+d := by omega
      refine ⟨d,by omega,?_⟩
      rw [hd,hu]
      grind
  have s := Nat.pow_le_pow_left small 2
  have expand : (g+2)^2 = g^2+4*g+4 := by grind
  omega

private theorem cubic (g n t : Nat) (big : 38 ≤ g)
    (lo : g+2 ≤ 16*n+8) (hi : 16*n ≤ g+2+8) (sum : g+1=4*n+t) :
    27*g^4 ≤ 1024*n*t^3 := by
  let u := 2*g+4-16*n
  have ru : 16*n+u = 2*g+4 := by unfold u; omega
  have r := rounded g (16*n) u big lo hi ru
  have e : 4*t = 2*g+u := by omega
  have h := tangent (4*t) (3*g)
  have eq : 3*(4*t)*(3*g)^2 = 27*g^2*u + 2*(3*g)^3 := by rw [e]; grind
  rw [eq] at h
  have bound : 27*g^2*u ≤ (4*t)^3 := Nat.le_of_add_le_add_right h
  calc
    27*g^4 = 27*g^2 * g^2 := by grind
    _ ≤ 27*g^2 * (16*n*u) := Nat.mul_le_mul_left _ r
    _ = (16*n) * (27*g^2*u) := by ac_rfl
    _ ≤ (16*n) * (4*t)^3 := Nat.mul_le_mul_left _ bound
    _ = 1024*n*t^3 := by grind

theorem optimize (H g : Nat) (pos : 1 ≤ H) (le : g ≤ H)
    (test : ∀ n t : Nat, 3 ≤ n → 4*n ≤ H → 1 ≤ t → t < H →
      g+1 = 4*n+t → n*t^3 < H^3) : 27*g^4 < 1024*H^3 := by
  by_cases small : g ≤ 37
  · calc
      27*g^4 = (27*g)*g^3 := by grind
      _ ≤ (27*g)*H^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)
      _ < 1024*H^3 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pos)
  · let n := (g+10)/16
    let t := g+1-4*n
    have lo : g+2 ≤ 16*n+8 := by unfold n; omega
    have hi : 16*n ≤ g+2+8 := by unfold n; omega
    have ng : 3 ≤ n := by unfold n;omega
    have s : g+1 = 4*n+t := by unfold t;omega
    have a := test n t ng (by omega) (by omega) (by omega) s
    have z := cubic g n t (by omega) lo hi s
    rw [Nat.mul_assoc 1024 n] at z
    exact Nat.lt_of_le_of_lt z (Nat.mul_lt_mul_of_pos_left a (by decide))

end DeltaOpt
