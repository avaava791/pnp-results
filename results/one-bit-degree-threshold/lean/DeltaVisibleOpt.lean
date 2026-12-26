import DeltaBiasRate

namespace DeltaVisibility
open MaxAffine TailMin

/-- The extremal raw visibility requirement. Free Boolean postprocessing
    of the selected inputs and the helper is allowed. -/
def Optimal (H V : Nat) :=
  (∃ N F, solo N F = H ∧ Requires N H V F) ∧
  ∀ N F, solo N F = H → ∃ E is, solo N E < H ∧
    Determines N F E is ∧ is.length ≤ V

theorem unique {H v w : Nat} (a : Optimal H v) (b : Optimal H w) : v=w := by
  obtain ⟨⟨N,F,hf,p⟩,ap⟩ := a
  obtain ⟨⟨M,G,hg,q⟩,bp⟩ := b
  obtain ⟨E,is,c,det,l⟩ := bp N F hf
  obtain ⟨K,js,e,d,r⟩ := ap M G hg
  exact Nat.le_antisymm (Nat.le_trans (p E c is det) l) (Nat.le_trans (q K e js d) r)

theorem upper {N H V : Nat} {F : Fn} (pos : 0 < H) (size : solo N F = H)
    (hard : Requires N H V F) : V ≤ rate H := by
  obtain ⟨L,h,l,a⟩ := leaf_bound pos (Nat.le_of_eq size) hard
  have cap : V ≤ H := by
    by_cases lt : V < L
    · omega
    rw [show L-V=0 by omega,Nat.mul_zero] at a;omega
  obtain ⟨E,c,d⟩ := (LimitRate.minimax pos).1 N F size
  exact Nat.le_trans (gates size cap hard E c) d

/-- The optimal visibility deficit has square-root order at every scale.
    V ≤ D(H) is one-sided. No converse gate bound is used. -/
theorem two_sided (H : Nat) (room : 2 ≤ H) :
    ∃ V, Optimal H V ∧ V ≤ rate H ∧ rate H ≤ H ∧
      4*(H+3) ≤ (H-V+4)^2 ∧ (H-V)*(H-V+18) ≤ 12*H := by
  obtain ⟨e,v,F,_,_,⟨sz,_⟩,hard,le,bd⟩ := DeltaBias.witness H room
  let P := fun s => ∃ N G, solo N G = H ∧ Requires N H (H-s) G
  have init : P (H-v) := by
    unfold P
    rw [show H-(H-v)=v by omega]
    exact ⟨_,_,sz,hard⟩
  obtain ⟨s,⟨N,G,c,r⟩,best⟩ := DeltaProfile.first P _ init
  have m := best _ init
  have h := square (by omega : 0 < H) (Nat.le_of_eq c) r
  have pos : 0 < s := by
    by_cases z : s=0
    · simp [z] at h;omega
    · omega
  refine ⟨H-s,⟨⟨N,G,c,r⟩,?_⟩,upper (by omega) c r,
    (coefficients H (by omega)).2.2.1,h,?_⟩
  · intro M K cost
    apply Classical.byContradiction
    intro no
    have small : P (s-1) := by
      refine ⟨M,K,cost,?_⟩
      intro E cheap is det
      have large : ¬ is.length ≤ H-s := fun l => no ⟨E,is,cheap,det,l⟩
      omega
    have := best _ small
    omega
  · have z : (H-v)*(H-v+18) ≤ 12*H := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at bd ⊢
      omega
    exact Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) z

end DeltaVisibility
