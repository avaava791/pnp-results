import Formula
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Cslib.Foundations.Data.Nat.PolynomialBound
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

namespace PNP
open Turing
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- The predicate for SAT ∈ P, using the upstream resource definitions.
    'satBit' specifies the output. Its own running time is irrelevant. -/
def SatP : Prop :=
  ∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
    MultiTapeTM.ComputableInTimeAndSpaceOfLength satBit encCNF encBool t s

def clock (c d n : ℕ) := c * (n + 1) ^ d

variable {k n : ℕ} {Q : Type}
def Ended {w : List Bool} (cf : Cfg k Bool Q w) (b : Bool) : Prop :=
  cf.state = none ∧ cf.output = [b]

def Wins (M : MultiTapeTM k Bool Q) (c d : ℕ) : Prop :=
  ∀ φ : Formula, let w := encodeCNF φ
                 Ended (M.runFrom (M.initCfg w) (clock c d w.length)) (satBit φ)

theorem space_from_clock (M : MultiTapeTM k Bool Q) {w : List Bool} {T : ℕ}
    (hh : (M.runFrom (M.initCfg w) T).state = none) :
    M.RunsInSpace w (k * (T + 1)) := by
  intro p
  let val (i : Fin k) (j : Fin (T+1)) :=
    (M.runFrom (M.initCfg w) j.val).workTapePos i
  let cells (i : Fin k) := Finset.univ.image (val i)
  have cover : ∀ z ∈ p.toRunPath, ∀ i, z.workTapePos i ∈ cells i := by
    rintro z ⟨j,rfl⟩ i
    have run : p.toRunPath j = M.runFrom (M.initCfg w) j.val := by
      rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
    rw [run]
    by_cases h : j.val ≤ T
    · exact Finset.mem_image.mpr ⟨⟨j.val,Nat.lt_succ_of_le h⟩,Finset.mem_univ _,rfl⟩
    · rw [M.runFrom_eq_of_halt (M.initCfg w) (Nat.le_of_not_ge h) hh]
      exact Finset.mem_image.mpr ⟨⟨T,by omega⟩,Finset.mem_univ _,rfl⟩
  apply (MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath cover).trans
  calc
    _ ≤ ∑ _i : Fin k, (T+1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.card_image_le.trans (by simp)
    _ = _ := by simp

theorem clock_form :
    SatP ↔ ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q)
      (c d : ℕ), Wins M c d := by
  constructor
  · rintro ⟨t,s,ht,_,k,Q,hQ,M,ok⟩
    obtain ⟨c,d,bound⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
    refine ⟨k,Q,hQ,M,c,d,?_⟩
    intro φ
    let w := encodeCNF φ
    let T := clock c d w.length
    have hh : (M.runFrom (M.initCfg w) T).state = none :=
      (ok φ).2.1 (MultiTapeNTM.ComputationPath.ofDeterministic M w T) (bound w.length)
    obtain ⟨u,hu,out⟩ := (ok φ).1
    refine ⟨hh,?_⟩
    have eq : M.runFrom (M.initCfg w) T = M.runFrom (M.initCfg w) u := by
      rcases le_total u T with h|h
      · exact M.runFrom_eq_of_halt _ h hu
      · exact (M.runFrom_eq_of_halt _ h hh).symm
    exact (congrArg Cfg.output eq).trans out
  · rintro ⟨k,Q,hQ,M,c,d,win⟩
    refine ⟨clock c d, fun n => k * (clock c d n + 1), ?_, ?_, k,Q,hQ,M,?_⟩
    · exact Cslib.polynomiallyBounded_iff_le.mpr ⟨c,d,fun _ => le_rfl⟩
    · refine Cslib.polynomiallyBounded_iff_le.mpr ⟨k * (c+1), d, ?_⟩
      intro n
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      exact Nat.mul_le_mul_left k (Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _)
    · intro φ
      have h := win φ
      exact ⟨⟨_,h.1,h.2⟩,MultiTapeTM.runsInTime_of_halted h.1,space_from_clock M h.1⟩

#print axioms space_from_clock
#print axioms clock_form
end PNP
