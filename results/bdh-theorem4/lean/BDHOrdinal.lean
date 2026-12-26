/-
  The reverse direction and the two-sided criterion in the pinned PA₁ model.
  No assumption of totality, domination, or correctness of a SAT machine.
-/
import EpsilonLevels
import WainerBridge

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment ONote

/-- Fill the exact hole in WainerBridge, including for non-normal syntax. -/
theorem dominated_all (o : ONote) : DominatedInPA o :=
  ⟨_, WainerPA.provably_total o, 0, fun _ _ ↦ le_rfl⟩

theorem codeBound_iff_condition (E : ℕ → ℕ → Prop) :
    CodeBound E ↔ BDHCondition E := by
  constructor
  · exact condition_of_codeBound
  · exact fastGrowing_bound_of_condition

theorem lengthBound_iff_condition (E : ℕ → ℕ → Prop) :
    LengthBound E ↔ BDHCondition E := by
  constructor
  · exact condition_of_lengthBound
  · intro hc
    obtain ⟨o, ho, M, hb⟩ := (codeBound_iff_condition E).mpr hc
    refine ⟨o, ho, M, fun k hk m hm ↦ ?_⟩
    obtain ⟨N, hN, he⟩ := hb k hk m hm
    exact ⟨N, Nat.size_le.mpr (lt_of_le_of_lt hN Nat.lt_two_pow_self), he⟩

/-- Generic version for any primitive recursive error predicate. -/
theorem bdh_d_iff_of (E : ℕ → ℕ → Prop) (hE : PrimrecPred fun p : ℕ × ℕ ↦ E p.1 p.2) :
    PA1Provable (sentenceDOf E hE) ↔ CodeBound E :=
  (bdh_b_of E hE).trans (codeBound_iff_condition E).symm

/-- Part (d) in the corrected one-tape SAT formalization, both directions. -/
theorem bdh_d_iff :
    PA1Provable sentenceD ↔
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k, ∃ N ≤ fastGrowing o k, ErrSAT2 m N :=
  bdh_d_iff_of ErrSAT2 errSAT2_primrec

theorem bdh_d_length_iff :
    PA1Provable sentenceD ↔
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
      ∃ N, Nat.size N ≤ fastGrowing o k ∧ ErrSAT2 m N :=
  bdh_b.trans (lengthBound_iff_condition ErrSAT2).symm

/-- Second route through the infinite theory and the old conditional lemma. -/
theorem ordinal_iff : (PAall ⊢ ∼sentenceA) ↔ OrdinalEnvelope :=
  full_iff_if_dominated (fun o _ ↦ dominated_all o)

theorem ordinal_length_iff : (PAall ⊢ ∼sentenceA) ↔ LengthBound ErrSAT2 :=
  negative_sentence.trans (infinite_iff.trans bdh_d_length_iff)

/-- This defines what a decision in the specified object theory means.
No proof of this disjunction is supplied here. -/
def DecidedHere : Prop := (PAall ⊢ sentenceA) ∨ (PAall ⊢ ∼sentenceA)

theorem decision_criterion :
    DecidedHere ↔ CorrectMachine ∨ LengthBound ErrSAT2 :=
  or_congr positive_iff ordinal_length_iff

theorem undecided_criterion :
    IndependentHere ↔ (∀ m, ∃ N, ErrSAT2 m N) ∧
      ∀ o : ONote, o.NF → ∀ M : ℕ, ∃ k ≥ M, ∃ m ≤ k,
        ∀ N, Nat.size N ≤ fastGrowing o k → ¬ ErrSAT2 m N := by
  unfold IndependentHere
  rw [positive_iff, ordinal_length_iff]
  unfold CorrectMachine LengthBound
  push Not
  rfl

/-- The ordinal quantifier ranges literally over all ordinals below ε₀. -/
theorem epsilon_iff : (PAall ⊢ ∼sentenceA) ↔
    ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
      ∃ N, Nat.size N ≤ WainerPA.level a k ∧ ErrSAT2 m N :=
  ordinal_length_iff.trans (WainerPA.length_index ErrSAT2)

theorem epsilon_decision_iff :
    ((PAall ⊢ sentenceA) ∨ (PAall ⊢ ∼sentenceA)) ↔
    (∃ m, ∀ N, ¬ ErrSAT2 m N) ∨
      ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
        ∃ N, Nat.size N ≤ WainerPA.level a k ∧ ErrSAT2 m N :=
  or_congr positive_iff epsilon_iff

end PNPProvability
