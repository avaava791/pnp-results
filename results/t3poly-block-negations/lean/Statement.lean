import CslibFrontier.Computability.Circuit.Boolean.NotCost
import CslibFrontier.Computability.Circuit.Monotone.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import M4bT3poly

/-!
# The two main statements, written out

The propositions below are the statements of `M4bT3poly.t3poly_polylog` and
`M4bT3poly.t3poly_general`, copied character for character from the statement file that was fixed
before the proofs were written. The `example`s check that the proved theorems have exactly these
types.

## Definitions used (all from CSLib Frontier `56275dc9`, CSLib `b4c4db6e`, Mathlib `3b556f81`)

* `Cslib.Circuits.Circuit σ n 1`: a straight-line program with an output wire.
  `Circuit.size` is the total number of gates (constants, NOT gates and unused gates included;
  inputs and the output selection are not counted).
* `Cslib.Circuits.Boolean.signature` / `interpretation`: constants, 1-input NOT, 2-input AND,
  2-input OR.
* `Program.cost Boolean.notCost`: the number of NOT gates (unused NOT gates are counted too).
* `Cslib.Circuits.Monotone.signature` / `interpretation`: constants, 2-input AND, 2-input OR.
* `Real.logb 2`: base-2 logarithm on the reals. `Nat.log 2`: floor of the base-2 logarithm.
-/

open Filter Cslib Cslib.Circuits

namespace Statement

/-- Statement 1 (block lengths at most polylogarithmic). -/
def T3polyPolylog : Prop :=
  ∀ (a A k : ℕ), a + 3 ≤ A →
    ∀ᶠ N in atTop, ∀ (m K : ℕ) (len : Fin K → ℕ) (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
      (blk : (v : Fin K) → Circuit Boolean.signature (len v) 1)
      (outer : Circuit Circuits.Monotone.signature K 1),
      2 ≤ m → m ≤ (Nat.log 2 N) ^ k →
      (∀ v, len v ≤ m) →
      (∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w))) →
      (∀ v, _root_.Monotone fun y => (blk v).eval Boolean.interpretation y 0) →
      (∀ v, (blk v).size ≤ N ^ a) →
      outer.size ≤ N ^ a →
      ∃ C : Circuit Boolean.signature N 1,
        C.size ≤ N ^ A ∧
        (C.program.cost Boolean.notCost : ℝ) ≤
          Real.logb 2 N - Real.logb 2 (Real.logb 2 N) + Real.logb 2 (Real.logb 2 m) + 3 ∧
        ∀ x, C.eval Boolean.interpretation x 0 =
          outer.eval Circuits.Monotone.interpretation
            (fun v => (blk v).eval Boolean.interpretation (fun i => x (emb v i)) 0) 0

/-- Statement 2 (general block lengths). -/
def T3polyGeneral : Prop :=
  ∀ (a A : ℕ), a + 5 ≤ A →
    ∀ᶠ N in atTop, ∀ (m K : ℕ) (len : Fin K → ℕ) (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
      (blk : (v : Fin K) → Circuit Boolean.signature (len v) 1)
      (outer : Circuit Circuits.Monotone.signature K 1),
      2 ≤ m →
      (∀ v, len v ≤ m) →
      (∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w))) →
      (∀ v, _root_.Monotone fun y => (blk v).eval Boolean.interpretation y 0) →
      (∀ v, (blk v).size ≤ N ^ a) →
      outer.size ≤ N ^ a →
      ∃ C : Circuit Boolean.signature N 1,
        C.size ≤ N ^ A ∧
        (C.program.cost Boolean.notCost : ℝ) ≤
          Real.logb 2 N - Real.logb 2 (Real.logb 2 N) + Real.logb 2 (Real.logb 2 m) + 3 ∧
        ∀ x, C.eval Boolean.interpretation x 0 =
          outer.eval Circuits.Monotone.interpretation
            (fun v => (blk v).eval Boolean.interpretation (fun i => x (emb v i)) 0) 0

example : T3polyPolylog := M4bT3poly.t3poly_polylog
example : T3polyGeneral := M4bT3poly.t3poly_general

end Statement
