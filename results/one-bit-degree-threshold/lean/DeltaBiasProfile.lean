import DeltaBiasWeight

namespace DeltaBias
open HalfFamily DeltaProfile DeltaCone MaxAffine DeltaVisibility
open TailMin (solo fee)

/-- The denominator e+2 is the same in both estimates, even
    when the excess e is fixed. -/
theorem bounds (H e : Nat) (room : 4*e+2 ≤ H) :
    ∃ s, Profile (H+1-e) H s ∧ H ≤ (e+2)*s+1 ∧ s ≤ saving H e ∧
      (e+2)*s ≤ H+3*e*(e+1) := by
  obtain ⟨F,need,cost,_⟩ := DeltaBias.family room
  obtain ⟨pay,total⟩ := DeltaBias.range room
  let P := fun s => ∃ f, Essential (H+1-e) f ∧ Hard (H+1-e) H (H-s) f
  have init : P (saving H e) := by
    refine ⟨F,need,?_⟩
    rw [show H-saving H e = required H e by omega]
    exact cost
  obtain ⟨s,⟨f,full,h⟩,minimal⟩ := first P _ init
  have hi := minimal _ init
  have ks : s ≤ H := by omega
  have low := (DeltaCone.bound h full).2
  rw [show H+1-(H+1-e)=e by omega,show H-(H-s)=s by omega] at low
  refine ⟨s,⟨⟨f,full,h⟩,?_⟩,low,hi,?_⟩
  · intro g ess sz
    have pos : 0 < s := by
      by_cases v : s = 0
      · rw [v,Nat.mul_zero] at low;omega
      · omega
    apply Classical.byContradiction
    intro no
    have bad : P (s-1) := by
      refine ⟨g,ess,sz,?_⟩
      intro E small
      have gt : ¬ fee (H+1-e) E g + s ≤ H := fun h => no ⟨E,small,h⟩
      omega
    have m := minimal _ bad
    omega
  · have hq := div_lower room
    unfold saving at hi
    have m := Nat.mul_le_mul_left (e+2)
      (show s+3 ≤ 3*e+(H+6)/(e+2) by omega)
    rw [Nat.mul_add (e+2) s,Nat.mul_add (e+2) (3*e),Nat.mul_comm (e+2) (3*e),
      Nat.mul_add (3*e)] at m
    have q := Nat.mul_div_le (H+6) (e+2)
    rw [Nat.mul_add (3*e)]
    omega

theorem zero (H : Nat) (room : 2 ≤ H) : Profile (H+1) H (H/2) := by
  obtain ⟨s,h,l,_,u⟩ := bounds H 0 room
  rw [show s=H/2 by omega] at h
  exact h

theorem modulus (H e j : Nat) (room : 4*e+2 ≤ H) (enough : j*(3*e*(e+1)+1) ≤ H) :
    ∃ s, Profile (H+1-e) H s ∧ (j-1)*H ≤ j*((e+2)*s) ∧ j*((e+2)*s) ≤ (j+1)*H := by
  obtain ⟨s,h,l,_,u⟩ := bounds H e room
  have a := Nat.mul_le_mul_left j l
  have b := Nat.mul_le_mul_left j u
  rw [Nat.mul_add,Nat.mul_one] at a enough
  rw [Nat.mul_add] at b
  refine ⟨s,h,?_⟩
  rw [Nat.sub_mul,Nat.one_mul,Nat.succ_mul j H]
  omega

end DeltaBias
