import LiftDecoder
import LiftWeight
import LiftStep

/- All finite budgets. The inequality for H not congruent to 2 mod 4
   runs Peel.rate_step backwards, without padding any minimal circuit. -/
namespace LiftRate
open List HalfFamily Cone LiftMap TailMin MaxAffine ScalarCost Maximum Ports
variable {n H r m k : Nat} {f : Bits → Bool}

/-- A condition on a finite truth table suffices for bounds at every scale. -/
theorem weighted (w : Nat → Nat) (pos : 0 < H) (upper : solo n f ≤ H)
    (hw : ∀ i < n, 1 ≤ w i) (sum : LiftWeight.total n w = n+k)
    (hard : ∀ V, LiftWeight.cost n w V < r → Robust n H f V)
    (lo : 0 < r) (hi : r ≤ H+k) : r ≤ rate (H+k) := by
  obtain ⟨g,cap,good⟩ := LiftWeight.weighted LiftStep.step n H k r f w pos upper hw sum hard
  obtain ⟨size,strong⟩ := LiftDecoder.lower lo hi cap good
  exact (LimitRate.lower_iff (by omega)).mpr ⟨_,_,size,strong⟩

theorem family (pos : 1 ≤ m) :
    ∃ f, solo (4*m) f = 4*m+2 ∧ ∀ a t, a < 4*m+2 → One (4*m) f t a → 3*m ≤ t := by
  obtain ⟨g,u,c⟩ := LiftWeight.amplify LiftStep.step m pos
  exact ⟨g,LiftDecoder.lower (B:=3*m) (by omega) (by omega) u c⟩

theorem block (pos : 1 ≤ m) : 3*m ≤ rate (4*m+2) := by
  obtain ⟨g,good⟩ := family pos
  exact (LimitRate.lower_iff (by omega)).mpr ⟨_,g,good⟩

theorem backward (pos : 1 ≤ H) (le : H ≤ n) :
    rate n + H ≤ rate H + n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : H = n+1
    · rw [e]; exact Nat.le_refl _
    have step := Peel.rate_step (H:=n) (by omega)
    have prev := ih (by omega)
    omega

theorem quarter (pos : 1 ≤ H) : 3*(H-2)/4 ≤ rate H := by
  by_cases h : H ≤ 2
  · omega
  let s := (H+1)/4
  have l := block (m:=s) (by omega)
  have b := backward (n:=4*s+2) pos (by omega)
  omega

theorem bounds (big : 5 ≤ H) :
    max (2*H/3) (3*(H-2)/4) ≤ rate H ∧ rate H ≤ H-2 := by
  obtain ⟨old,u⟩ := GlobalBounds.rate_bounds big
  exact ⟨Nat.max_le.mpr ⟨old,quarter (by omega)⟩,u⟩

theorem jump (pos : 1 ≤ H) (k : Nat) :
    (k-1)*rate H ≤ maximum H k := by
  obtain ⟨h,rfl⟩ : ∃ h, H=h+1 := ⟨H-1,by omega⟩
  obtain ⟨q,size,_,hard⟩ := LimitRate.hard pos
  have c := compare k size
  obtain ⟨a,b,d,_,v,e⟩ := pair (h+1+1) k h q
  have p := bound v
  rw [size] at p
  cases k with
  | zero => simp
  | succ k =>
    have t := Nat.mul_le_mul_left k (hard (by omega : a < h+1) v)
    rw [Nat.succ_mul] at e
    rw [Nat.add_sub_cancel]
    omega

theorem jump_all (pos : 1 ≤ H) (k : Nat) :
    (k-1)*(3*(H-2)/4) ≤ maximum H k :=
  Nat.le_trans (Nat.mul_le_mul_left _ (quarter pos)) (jump pos k)

end LiftRate

