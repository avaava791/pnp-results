/-
  The reverse direction uses only BDHMain and InfinitePA.
  No assumption of totality, domination, or correctness of a SAT machine.
-/
import ReverseTotal
import InfinitePA

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment ONote

/-- Eventual simultaneous bounds measured by the natural input code. -/
def CodeBound (E : ℕ → ℕ → Prop) : Prop :=
  ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k, ∃ N ≤ fastGrowing o k, E m N

/-- Same criterion measured by the binary length of the input. -/
def LengthBound (E : ℕ → ℕ → Prop) : Prop :=
  ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
    ∃ N, Nat.size N ≤ fastGrowing o k ∧ E m N

theorem condition_of_codeBound {E : ℕ → ℕ → Prop} : CodeBound E → BDHCondition E := by
  rintro ⟨o, _, M, hb⟩
  exact eventual_bound (WainerPA.provably_total o) M hb

theorem condition_of_length_level {E : ℕ → ℕ → Prop} (o : ONote) (M : ℕ)
    (hb : ∀ k ≥ M, ∀ m ≤ k, ∃ N, Nat.size N ≤ fastGrowing o k ∧ E m N) :
    BDHCondition E := by
  have hp := exp2_provablyTotal.mono (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  have hg : ArithmeticTheory.ProvablyTotal 𝗣𝗔 (fun v : Fin 1 → ℕ ↦ 2 ^ fastGrowing o (v 0)) := by
    simpa [List.Vector.get_ofFn] using hp.comp
      (h := fun _ ↦ fun v : Fin 1 → ℕ ↦ fastGrowing o (v 0))
      (fun _ ↦ WainerPA.provably_total o)
  refine eventual_bound hg M ?_
  intro k hk m hm
  obtain ⟨N, hN, he⟩ := hb k hk m hm
  exact ⟨N, (Nat.size_le.mp hN).le, he⟩

theorem condition_of_lengthBound {E : ℕ → ℕ → Prop} : LengthBound E → BDHCondition E := by
  rintro ⟨o, _, M, hb⟩
  exact condition_of_length_level o M hb

theorem bdh_d_reverse (o : ONote) (M : ℕ)
    (hb : ∀ k ≥ M, ∀ m ≤ k, ∃ N ≤ fastGrowing o k, ErrSAT2 m N) :
    PA1Provable sentenceD :=
  bdh_b.mpr (eventual_bound (WainerPA.provably_total o) M hb)

theorem bdh_d_length_reverse (o : ONote) (M : ℕ)
    (hb : ∀ k ≥ M, ∀ m ≤ k, ∃ N, Nat.size N ≤ fastGrowing o k ∧ ErrSAT2 m N) :
    PA1Provable sentenceD :=
  bdh_b.mpr (condition_of_length_level o M hb)

theorem allPA_reverse (hb : LengthBound ErrSAT2) : PAall ⊢ ∼sentenceA :=
  negative_sentence.mpr (infinite_iff.mpr (bdh_b.mpr (condition_of_lengthBound hb)))

end PNPProvability
