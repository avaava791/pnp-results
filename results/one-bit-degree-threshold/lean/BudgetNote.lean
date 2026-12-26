import DeltaCubicTheorem
import DeltaQuadRate

/- A corollary for an inclusive cap b on the encoder and a numerical example. -/
namespace BudgetNote
open HalfFamily DeltaCone DeltaDegree TailMin

/-- An attained maximum of minimum decoder sizes with encoder cost at most b. -/
def Opt (H b d : Nat) : Prop :=
  (∃ n f, Essential n f ∧ AtMost n 3 f ∧ solo n f = H ∧
    ∀ E, solo n E ≤ b → d ≤ fee n E f) ∧
  ∀ n f, Essential n f → AtMost n 3 f → solo n f = H →
    ∃ E, solo n E ≤ b ∧ fee n E f ≤ d

theorem unique {H b d d' : Nat} (x : Opt H b d) (y : Opt H b d') : d = d' := by
  obtain ⟨⟨n,f,p,q,h,v⟩,upper⟩ := x
  obtain ⟨⟨m,g,a,c,k,w⟩,other⟩ := y
  obtain ⟨E,u,l⟩ := other n f p q h
  obtain ⟨F,r,t⟩ := upper m g a c k
  exact Nat.le_antisymm (Nat.le_trans (v E u) l) (Nat.le_trans (w F r) t)

theorem monotone {H b c d t : Nat} (bc : b ≤ c) (x : Opt H b d) (y : Opt H c t) :
    t ≤ d := by
  obtain ⟨n,f,p,q,h,w⟩ := y.1
  obtain ⟨E,u,l⟩ := x.2 n f p q h
  exact Nat.le_trans (w E (Nat.le_trans u bc)) l

theorem strict {H d : Nat} (pos : 0 < H) : Opt H (H-1) d ↔ DeltaTri.Optimal H d := by
  have h (n : Nat) (E : Bits → Bool) : solo n E ≤ H-1 ↔ solo n E < H := by omega
  simp only [Opt,DeltaTri.Optimal,Hard,h]

private theorem direct (n b : Nat) (f : Bits → Bool) :
    ∃ E, solo n E ≤ b ∧ fee n E f ≤ solo n f := by
  obtain ⟨a,ha,t,ht,v,_⟩ := ScalarCost.pair n 1 b f
  exact LimitRate.one_iff.mp (Bundles.relax v ht ha)

theorem sandwich {H b v : Nat} (cap : b < H) (opt : DeltaTri.Optimal H v) (le : v ≤ H) :
    ∃ d, Opt H b d ∧ v ≤ d ∧ d ≤ H := by
  let P := fun s => ∃ n f, Essential n f ∧ AtMost n 3 f ∧ solo n f = H ∧
    ∀ E, solo n E ≤ b → H-s ≤ fee n E f
  obtain ⟨n,f,p,q,h,w⟩ := opt.1
  have start : P (H-v) := by
    refine ⟨n,f,p,q,h,fun E cheap => ?_⟩
    rw [show H-(H-v)=v by omega]
    exact w E (Nat.lt_of_le_of_lt cheap cap)
  obtain ⟨s,lower,best⟩ := DeltaProfile.first P _ start
  have := best _ start
  refine ⟨H-s,⟨lower,?_⟩,by omega,by omega⟩
  intro m g full deg cost
  by_cases z : s = 0
  · rw [z,Nat.sub_zero,←cost]
    exact direct m b g
  apply Classical.byContradiction
  intro no
  have smaller : P (s-1) := by
    refine ⟨m,g,full,deg,cost,fun E cheap => ?_⟩
    have bad : ¬ fee m E g ≤ H-s := fun l => no ⟨E,cheap,l⟩
    omega
  have := best _ smaller
  omega

/-- One threshold works simultaneously for every nonnegative integer cap below H. -/
theorem uniform (j : Nat) :
    ∃ N, ∀ H ≥ N, ∀ b < H, ∃ d, Opt H b d ∧ d ≤ H ∧ j*(H-d) < H := by
  obtain ⟨N,lim⟩ := DeltaTri.cubic_limit j
  refine ⟨N, fun H big b cap => ?_⟩
  obtain ⟨v,x,le,gap⟩ := lim H big
  obtain ⟨d,y,lower,upper⟩ := sandwich cap x le
  exact ⟨d,y,upper,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left j (by omega)) gap⟩

theorem example1021 :
    (∃ d, DeltaQuad.Optimal 1021 d ∧ d ≤ 681) ∧
    (∃ f, Essential 1001 f ∧ AtMost 1001 3 f ∧ Hard 1001 1021 937 f) := by
  obtain ⟨d,x,_,u,_⟩ := DeltaQuad.bounds 1021 (by decide)
  obtain ⟨f,p,q,h,_⟩ := DeltaTriAnchor.family (H:=1021) (e:=21)
    DeltaTriAnchor.robust_all (by decide) (by decide)
  exact ⟨⟨d,x,u⟩,⟨f,p,q,h⟩⟩

end BudgetNote
