import DeltaModFourCost
import DeltaTriLift

/- A degree certificate for the three parity blocks gives an unconditional
   lower bound on the cubic optimum. It exceeds the best private cost of
   any residue test modulo four from H=20 on. -/
namespace DeltaTri
open List HalfFamily DeltaCone TripleSpec
open DeltaDegree (AtMost)
open TailMin (solo fee)

private theorem linear_parity {N : Nat} (A : List Nat) (within : ∀ i ∈ A, i < N) :
    AtMost N 1 (fun x => Cut.xorOn x A) := by
  induction A with
  | nil => exact .raise (.const false) (by decide)
  | cons a A ih =>
    exact .add (.input a (within a mem_cons_self))
      (ih (fun i h => within i (mem_cons_of_mem _ h)))

theorem baseline {H d : Nat} (pos : 3 ≤ H) (opt : Optimal H d) : 2*H/3 ≤ d := by
  obtain ⟨A,B,C,s,ab,bc,len,_,price⟩ := GlobalBounds.blocks pos
  have a := linear_parity A (N:=H) (fun i h => s.within i (by simp [h]))
  have b := linear_parity B (N:=H) (fun i h => s.within i (by simp [h]))
  have c := linear_parity C (N:=H) (fun i h => s.within i (by simp [h]))
  have cert : AtMost H 3 (q A B C) := .raise (.product (.add a c) (.add b c)) (by decide)
  obtain ⟨E,cheap,small⟩ := opt.2 H _ (DeltaQuad.triangle s len).1 cert
    ((TripleLower.exact_size s).trans len)
  have one : Ports.One H (q A B C) (fee H E (q A B C)) (solo H E) :=
    LimitRate.one_iff.mpr ⟨E,Nat.le_refl _,Nat.le_refl _⟩
  exact Nat.le_trans (by rw [← price]; exact
    (TripleLower.lower (TripleMix.shape s) ab bc one (by omega)).1) small

end DeltaTri

namespace DeltaModFour
open DeltaCone

/-- No cubic optimum at budget twenty or more is attained by a
    residue test modulo four, or its complement, on at least three inputs. -/
theorem excluded {N H d r : Nat} {s : Bool} (hn : 3 ≤ N)
    (opt : DeltaTri.Optimal H d) (hard : Hard N H d (test r s)) : H ≤ 19 := by
  by_cases pos : 3 ≤ H
  · have a := DeltaTri.baseline pos opt
    have b := decode hard (by omega) hn
    by_cases big : 4 ≤ N
    · have p := cost r N s big
      rw [hard.1] at p
      omega
    omega
  omega

end DeltaModFour
