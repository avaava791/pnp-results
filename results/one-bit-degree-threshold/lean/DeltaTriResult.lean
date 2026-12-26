import DeltaTriFaces
import DeltaModFourExclude

namespace DeltaTriSmall
open HalfFamily DeltaCone DeltaDegree MaxAffine
open DeltaTriFour (Profile required)

theorem seven : Seven := fun _ _ hi hj lt _ ok => lower hi hj lt ok

theorem exact_size : TailMin.solo 6 fn = 7 := by
  obtain ⟨C,len,v⟩ := TailMin.solo_optimal 6 fn
  refine Nat.le_antisymm upper ?_
  rw [← len]
  apply seven 0 2 (by decide) (by decide) (by decide)
  intro x y _ h
  rw [← project,← project,← v _ (DeltaCore.inside _ _),← v _ (DeltaCore.inside _ _)]
  exact h

theorem witness (H : Nat) (room : 7 ≤ H) :
    ∃ f, Essential (H-1) f ∧ AtMost (H-1) 3 f ∧ Hard (H-1) H (required H) f ∧
      DeltaVisibility.Requires (H-1) H (required H) f :=
  DeltaTriFour.witness fn upper degree (strong seven) H room

theorem bounds (H : Nat) (room : 7 ≤ H) :
    ∃ d, DeltaTri.Optimal H d ∧ H-3-H/4 ≤ d ∧ d ≤ rate H ∧ rate H ≤ H :=
  DeltaTriFour.bounds fn upper degree (strong seven) H room

theorem all_bounds (H : Nat) (pos : 1 ≤ H) :
    ∃ d, DeltaTri.Optimal H d ∧ 3*H ≤ 4*d+12 ∧ d ≤ rate H ∧ rate H ≤ H :=
  DeltaTriFour.all_bounds fn upper degree (strong seven) H pos

theorem profile (H : Nat) (room : 7 ≤ H) :
    ∃ d, Profile H d ∧ H-3-H/4 ≤ d ∧ 4*d ≤ 3*H+1 :=
  DeltaTriFour.profile fn upper degree (strong seven) H room

theorem profile_modulus (j H : Nat) (room : 7 ≤ H) (large : 12*j < H) :
    ∃ d, Profile H d ∧ j*(3*H) < j*(4*d)+H ∧ j*(4*d) < j*(3*H)+H :=
  DeltaTriFour.profile_modulus fn upper degree (strong seven) j H room large

theorem gap (H : Nat) (room : 41 ≤ H) :
    ∃ a b, DeltaQuad.Optimal H a ∧ DeltaTri.Optimal H b ∧ a < b :=
  DeltaTriFour.gap fn upper degree (strong seven) H room

theorem profile_limit (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, Profile H d ∧ j*(3*H) < j*(4*d)+H ∧ j*(4*d) < j*(3*H)+H :=
  DeltaTriFour.profile_limit fn upper degree (strong seven) j

theorem rigidity {H N d : Nat} {f : Bits → Bool} (room : 41 ≤ H)
    (opt : DeltaTri.Optimal H d) (hard : Hard N H d f) (full : Essential N f) :
    2 ≤ N ∧ N ≤ H-1 ∧ ¬DeltaDerivative.Quadratic N f :=
  DeltaTriFour.rigidity fn upper degree (strong seven) room opt hard full

end DeltaTriSmall

