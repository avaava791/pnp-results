import DeltaTriComplete
import DeltaAnchorCircuit
import DeltaAnchorFirm

/- Cubic main theorem. All finite checks are kernel terms. The profile
   parameter e counts gates in excess of the arity lower bound N-1. -/
namespace DeltaTriAnchor
open DeltaTriExchange

theorem four (n : Nat) (hn : 3 ≤ n) : FourPairs n :=
  DeltaTriTight.anchorPairs DeltaTriTight.hard DeltaTriTight.firm n hn

theorem all_pairs (n : Nat) (hn : 1 ≤ n) : PairBound n := by
  by_cases h : 3 ≤ n
  · exact (four_iff h).mpr (four n h)
  obtain rfl|rfl : n=1 ∨ n=2 := by omega
  · exact one
  · exact two

theorem robust_all : TwoOmissions := four_reduce four

theorem fixed_bounds {e H : Nat} (pos : 1 ≤ e) (room : 3*e+1 ≤ H) :
    ∃ d, Profile H e d ∧ (e+1)*H ≤ (e+2)*d + 2*e*(e+1) ∧ (e+2)*d ≤ (e+1)*H + 1 :=
  profile_bounds robust_all pos room

theorem fixed_limit {e : Nat} (pos : 1 ≤ e) (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, Profile H e d ∧
      j*((e+1)*H) < j*((e+2)*d)+H ∧ j*((e+2)*d) < j*((e+1)*H)+H :=
  profile_limit robust_all pos j

end DeltaTriAnchor

namespace DeltaTri
open DeltaTriAnchor (robust_all)

theorem sharp_bounds (H : Nat) (pos : 1 ≤ H) :
    ∃ d, Optimal H d ∧ d ≤ MaxAffine.rate H ∧ MaxAffine.rate H ≤ H ∧
      (H-d)*(H-d+12) ≤ 8*H :=
  DeltaTriAnchor.bounds robust_all H pos

theorem all_degree_bound (H : Nat) (pos : 1 ≤ H) :
    (H-MaxAffine.rate H)*(H-MaxAffine.rate H+12) ≤ 8*H :=
  DeltaTriAnchor.unrestricted robust_all H pos

theorem sharp_modulus (j H : Nat) (pos : 1 ≤ H) (big : 8*j^2 < H+12*j) :
    ∃ d, Optimal H d ∧ d ≤ H ∧ j*(H-d) < H :=
  DeltaTriAnchor.modulus robust_all j H pos big

theorem sandwich (H : Nat) (large : 5 ≤ H) :
    ∃ d, Optimal H d ∧ d ≤ H-2 ∧ (H-d)*(H-d+12) ≤ 8*H := by
  obtain ⟨d,a,hi,_,s⟩ := sharp_bounds H (by omega)
  exact ⟨d,a,Nat.le_trans hi ((MaxAffine.coefficients H (by omega)).2.2.2.2.1 large),s⟩

/-- No fixed positive fraction of H can be saved uniformly, even
    allowing a fixed additive constant b. -/
theorem no_gap (k b : Nat) (_pos : 0 < k) :
    ∃ N, ∀ H ≥ N, ∀ d, Optimal H d → k*H+k*b < k*d+H := by
  obtain ⟨N,lim⟩ := cubic_limit (2*k)
  refine ⟨max N (2*(k*b)),?_⟩
  intro H big d opt
  obtain ⟨d',opt',_,t⟩ := lim H (by omega)
  rw [unique opt' opt,Nat.mul_assoc,Nat.mul_sub] at t
  omega

end DeltaTri
