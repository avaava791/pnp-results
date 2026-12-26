/-
  Ben-David–Halevi Theorem 4 for the corrected SAT error relation `ErrSAT2`
  (`BDHEncoding.lean`: same machine model and clock as `BDHCore`, polynomially faithful input
  encoding).  Parts (a), (b), (c), the classical form of (b) with `𝗣𝗔`-provably total functions,
  and the input-length form of (b).
-/
import BDHEncoding
import BDHTheorem4
import BDHProvablyTotal
import BDHLength

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- `D` ("P ≠ NP" side, for this machine model and encoding): `∀m ∃N ErrSAT2(m,N)`. -/
noncomputable abbrev sentenceD : Sentence ℒₒᵣ := sentenceDOf ErrSAT2 errSAT2_primrec

/-- `A` ("SAT ∈ P" side): `∃m ∀N ¬ErrSAT2(m,N)`. -/
noncomputable abbrev sentenceA : Sentence ℒₒᵣ := sentenceAOf ErrSAT2 errSAT2_primrec

lemma models_sentenceD_iff : ℕ↓[ℒₒᵣ] ⊧ sentenceD ↔ ∀ m, ∃ N, ErrSAT2 m N :=
  models_sentenceDOf_iff ErrSAT2 errSAT2_primrec

lemma models_sentenceA_iff : ℕ↓[ℒₒᵣ] ⊧ sentenceA ↔ ∃ m, ∀ N, ¬ ErrSAT2 m N :=
  models_sentenceAOf_iff ErrSAT2 errSAT2_primrec

/-- **Theorem 4 (a)**: if some clocked machine decides SAT, `PA₁ ⊢ A`. -/
theorem bdh_a (h : ∃ m, ∀ N, ¬ ErrSAT2 m N) : PA1Provable sentenceA :=
  bdh_a_of ErrSAT2 errSAT2_primrec h

/-- **Theorem 4 (b)**: `PA₁ ⊢ D` iff there is a Σ₁ formula `θ(b,k)` with `𝗣𝗔 ⊢ ∀k ∃b θ(b,k)`
such that, whenever `θ(b,k)` holds in ℕ, every machine `m ≤ k` errs on some input `N ≤ b`. -/
theorem bdh_b : PA1Provable sentenceD ↔ BDHCondition ErrSAT2 :=
  bdh_b_of ErrSAT2 errSAT2_primrec

/-- **Theorem 4 (c)**: `PA₁` decides the question iff `A` is true or the condition of (b) holds. -/
theorem bdh_c :
    (PA1Provable sentenceA ∨ PA1Provable sentenceD) ↔
      (∃ m, ∀ N, ¬ ErrSAT2 m N) ∨ BDHCondition ErrSAT2 :=
  bdh_c_of ErrSAT2 errSAT2_primrec

/-- `PA₁` does not prove both `A` and `D`. -/
theorem not_both : ¬ (PA1Provable sentenceA ∧ PA1Provable sentenceD) :=
  not_both_of ErrSAT2 errSAT2_primrec

/-- **Theorem 4 (b), classical form**: `PA₁ ⊢ D` iff a `𝗣𝗔`-provably total function bounds, at
every `k`, an error of every machine `m ≤ k`. -/
theorem bdh_b_provablyTotal :
    PA1Provable sentenceD ↔ ∃ f : (Fin 1 → ℕ) → ℕ, ArithmeticTheory.ProvablyTotal 𝗣𝗔 f ∧
      ∀ k, ∀ m ≤ k, ∃ N ≤ f ![k], ErrSAT2 m N :=
  bdh_b_provablyTotal_of ErrSAT2 errSAT2_primrec

/-- **Theorem 4 (b), input-length form**: as `bdh_b`, with "some input of length `≤ b`". -/
theorem bdh_b_length : PA1Provable sentenceD ↔ BDHConditionLen ErrSAT2 :=
  bdh_b_length_of ErrSAT2 errSAT2_primrec

/-- **Theorem 4 (c), input-length form.** -/
theorem bdh_c_length :
    (PA1Provable sentenceA ∨ PA1Provable sentenceD) ↔
      (∃ m, ∀ N, ¬ ErrSAT2 m N) ∨ BDHConditionLen ErrSAT2 :=
  bdh_c_length_of ErrSAT2 errSAT2_primrec

end PNPProvability
