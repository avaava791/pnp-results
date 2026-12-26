import Rewire
import Jump

namespace PortStep
open List Cone Cut JointGain TotalMin Rewire Jump
variable {V : Type} {ids : List V} {n b h : Nat} {f : V → HalfFamily.Bits → Bool}

theorem trade (ids : List V) (n : Nat) (f : V → HalfFamily.Bits → Bool) (b h : Nat) :
    value ids n f (b+1) h ≤ value ids n f b (h+1) + (ids.length-1) := by
  obtain ⟨P,w,c,l,ok⟩ := realize ids n f b (h+1)
  apply TotalMin.iff_le.mp
  by_cases free : P.gates.length ≤ h
  · exact ⟨P,by omega,free,by omega,ok⟩
  cases e : P.gates with
  | nil => simp [e] at free
  | cons g gs =>
    have valid : Provides (Bank.encode gs (step g P.out)) (enc P)
        [emit g P.out] (routeAt g P.out) := by
      rw [enc,e]
      exact one_gate gs g P.out
    obtain ⟨Q,out,gates,costEq,v⟩ := reroute P gs [emit g P.out] _ valid ids
    have width := step_size g P.out
    rw [e,length_cons] at c costEq
    rw [length_cons,length_nil,Nat.mul_one] at costEq
    exact ⟨Q,by rw [out];omega,by rw [gates];omega,by omega,
      fun x hx i hi => (v i x).trans (ok x hx i hi)⟩

theorem many (ids : List V) (n : Nat) (f : V → HalfFamily.Bits → Bool) (b h r : Nat) :
    value ids n f (b+r) h ≤ value ids n f b (h+r) + (ids.length-1)*r := by
  induction r generalizing h with
  | zero => simp
  | succ r ih =>
    have a := trade ids n f (b+r) h
    have c := ih (h+1)
    rw [Nat.add_succ,Nat.add_succ,Nat.mul_succ]
    change value ids n f (b+r+1) h ≤ value ids n f b (h+r+1) + _
    rw [show h+1+r = (h+r)+1 by omega] at c
    omega

theorem slack_mono (ids : List V) (n : Nat) (f : V → HalfFamily.Bits → Bool) (b h r : Nat) :
    slack ids n f (b+r) h ≤ slack ids n f b (h+r) := by
  have a := many ids n f b h r
  have c := slack_eq ids n f (b+r) h
  have d := slack_eq ids n f b (h+r)
  rw [Nat.mul_add] at d
  omega

/-- An unusually large jump certifies a quantitative advantage
    from one more bit *at the smaller bank budget*. -/
theorem width_gain (ids : List V) (n : Nat) (f : V → HalfFamily.Bits → Bool) (b h : Nat) :
    dropAt ids n f b h ≤ ids.length-1 + (value ids n f b h - value ids n f (b+1) h) := by
  have e := trade ids n f b h
  unfold dropAt
  omega

theorem tight_back (e : slack ids n f b (h+1) = 0) :
    slack ids n f (b+1) h = 0 := by
  have a := slack_mono ids n f b h 1
  omega

end PortStep
