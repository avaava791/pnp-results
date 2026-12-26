/-
  A partial converse of Theorem 4 (d): if the error bound is eventually dominated by a finite
  level `F_n` of the fast-growing hierarchy (mathlib's `ONote.fastGrowing`, `n < ω`), then
  `PA₁ ⊢ D`.  (Each `F_n`, `n < ω`, is primitive recursive, hence `𝗜𝚺₁`-provably total by
  Parsons' theorem.)  The full converse for every `α < ε₀`, which needs `𝗣𝗔 ⊢ "F_α is total"`,
  is `bdh_d_iff` in `BDHOrdinal.lean` (with `pa_total` in `ReverseTotal.lean`).
-/
import BDHMain
import Mathlib.SetTheory.Ordinal.Notation

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

lemma fundamentalSequence_ofNat_succ (n : ℕ) :
    ONote.fundamentalSequence (ONote.ofNat (n + 1)) = Sum.inl (some (ONote.ofNat n)) := by
  cases n <;> rfl

lemma fastGrowing_ofNat_succ (n : ℕ) :
    ONote.fastGrowing (ONote.ofNat (n + 1)) = fun i ↦ (ONote.fastGrowing (ONote.ofNat n))^[i] i :=
  ONote.fastGrowing_succ _ (fundamentalSequence_ofNat_succ n)

/-- Every finite level `F_n` of the fast-growing hierarchy is primitive recursive. -/
lemma primrec_fastGrowing_ofNat (n : ℕ) : Primrec (ONote.fastGrowing (ONote.ofNat n)) := by
  induction n with
  | zero => simpa using Primrec.succ
  | succ n ih =>
    rw [fastGrowing_ofNat_succ]
    exact Primrec.nat_iterate Primrec.id Primrec.id (ih.comp Primrec.snd).to₂

/-- Domination by a finite level `F_n` gives condition (b). -/
theorem condition_of_fastGrowing_finite {Err : ℕ → ℕ → Prop} (n M : ℕ)
    (hb : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ ONote.fastGrowing (ONote.ofNat n) k, Err m N) :
    BDHCondition Err :=
  condition_of_primrec_eventual_bound _ (primrec_fastGrowing_ofNat n) M hb

/-- **Partial converse of Theorem 4 (d)** for `ErrSAT2`: if for some `n < ω` and all large `k`
every machine `m ≤ k` errs on an input `N ≤ F_n(k)`, then `PA₁ ⊢ D`. -/
theorem pa1Provable_D_of_fastGrowing_finite (n M : ℕ)
    (hb : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ ONote.fastGrowing (ONote.ofNat n) k, ErrSAT2 m N) :
    PA1Provable sentenceD :=
  bdh_b.mpr (condition_of_fastGrowing_finite n M hb)

end PNPProvability
