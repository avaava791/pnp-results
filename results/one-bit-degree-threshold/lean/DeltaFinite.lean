import DeltaSharp

/- The integer arithmetic of the square-root estimate only needs the
   exact encoder lower bound from eight triples onwards. The existing
   quarter bound covers every smaller budget. -/
namespace DeltaFinite
open Cone DeltaFloor DeltaSharp MaxAffine

/-- The only circuit reduction needed above the finite cases. -/
def Step : Prop :=
  ∀ (C : Circuit) (t : Nat), 7 ≤ t → Omits C t →
    ∃ D : Circuit, (Omits D (t-1) ∧ D.gates.length + 4 ≤ C.gates.length) ∨
      4*t+7 ≤ C.gates.length

/-- Two omitted coordinates in a total of t+2 triples, placed last. -/
def Exact (t : Nat) : Prop :=
  ∀ C : Circuit, Omits C t → 4*t+7 ≤ C.gates.length

theorem propagate (ind : Step) (base : Exact 6) (t : Nat) (large : 6 ≤ t) : Exact t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases stop : t+1 = 6
    · rw [stop];exact base
    intro C ok
    obtain ⟨D,⟨good,cost⟩|bound⟩ := ind C (t+1) (by omega) ok
    · have h := ih (by omega) D good
      omega
    · exact bound

theorem place (t : Nat) (exact_t : Exact t) : PairAt (t+2) := by
  intro S valid count F ok
  obtain ⟨D,len,omits⟩ := DeltaFloor.reorder valid count ok
  have h := exact_t D omits
  omega

theorem pairBound (ind : Step) (small : ∀ t : Nat, 1 ≤ t → t ≤ 6 → Exact t) :
    PairBound := by
  intro n hn
  obtain ⟨t,rfl⟩ : ∃ t : Nat, n = t+2 := ⟨n-2,by omega⟩
  apply place
  by_cases early : t ≤ 6
  · exact small t (by omega) early
  · exact propagate ind (small 6 (by omega) (by omega)) t (by omega)

/-- No hypothesis on small circuits or truth tables enters this estimate. -/
theorem early (H : Nat) (pos : 1 ≤ H) (small : H < 147) :
    (H-rate H)^2 < 12*H := by
  by_cases tiny : H < 3
  · have h := Nat.pow_le_pow_left (show H-rate H ≤ 2 by omega) 2
    omega
  have q := LiftRate.quarter pos
  have le : 4*(H-rate H) ≤ H+9 := by omega
  have sq := Nat.pow_le_pow_left le 2
  have h2 := Nat.mul_le_mul_right H (show H ≤ 146 by omega)
  rw [Nat.mul_pow, Nat.pow_two (H+9), Nat.add_mul, Nat.mul_add] at sq
  omega

private theorem tailFloor (ind : Step) (base : Exact 6) {H u : Nat}
    (large : 147 ≤ H) (up : H < 3*(u+1)^2) : PairAt (u+1) := by
  have big : 7 ≤ u := by
    apply Nat.le_of_not_gt
    intro lt
    have h := Nat.pow_le_pow_left (show u+1 ≤ 7 by omega) 2
    omega
  rw [show u+1 = (u-1)+2 by omega]
  exact place _ (propagate ind base _ (by omega))

theorem late (ind : Step) (base : Exact 6) (H : Nat) (large : 147 ≤ H) :
    (H-rate H)^2 < 12*H :=
  conditional_at H (by omega) (fun _ _ _ up => tailFloor ind base large up)

/-- Exact 6 asks for 31 gates on 24 inputs. For the square-root estimate
    no other base cases are required, even for the smallest budgets. -/
theorem square (ind : Step) (base : Exact 6) (H : Nat) (pos : 1 ≤ H) :
    (H-rate H)^2 < 12*H := by
  by_cases small : H < 147
  · exact early H pos small
  · exact late ind base H (by omega)

theorem early_shifted (H : Nat) (small : H < 147) :
    (H-rate H+2)^2 < 12*(H+1) := by
  by_cases tiny : H ≤ 8
  · have b := Nat.mul_le_mul_right H tiny
    have h := Nat.pow_le_pow_left (show H-rate H+2 ≤ H+2 by omega) 2
    rw [Nat.pow_two (H+2), Nat.add_mul H 2, Nat.mul_add H H 2] at h
    omega
  have q := LiftRate.quarter (show 1 ≤ H by omega)
  have le : 4*(H-rate H+2) ≤ H+17 := by omega
  have sq := Nat.pow_le_pow_left le 2
  have h2 := Nat.mul_le_mul_right H (show H ≤ 146 by omega)
  rw [Nat.mul_pow, Nat.pow_two (H+17), Nat.add_mul, Nat.mul_add] at sq
  omega

/-- Exact integer translation of the stronger shifted square-root estimate. -/
theorem shifted (ind : Step) (base : Exact 6) (H : Nat) :
    (H-rate H+2)^2 < 12*(H+1) := by
  by_cases small : H < 147
  · exact early_shifted H small
  · exact shifted_at H (by omega) (fun _ _ _ up => tailFloor ind base (by omega) up)

end DeltaFinite
