module

import all CslibFrontier.Computability.Circuit.Boolean.SparseWindow
public import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer
public import CslibFrontier.Computability.Circuit.Boolean.MonotoneTest

/-!
# Re-exporting non-public parts of `SparseWindow`

In CSLib Frontier `56275dc9`, `SparseWindow.maskedWindow`, `recurrence` and `thr` are not marked
`public` inside their `module` file, so other files cannot refer to them. Only this file reads them
via `import all`, and re-states the results using public names only (`Circuit`, `bandEval`,
`weight`, `windowedInverterBinaryBound`, ...). The remaining proofs live in ordinary
(non-`module`) files. `import all` only widens visibility; it does not change any evaluation
function, cost or monotonicity statement.

* `M4bShim.band`: the monotone band circuit. It uses `maskedWindow` with singleton masks, and
  `recurrence` to put the size bound in closed form.
* `M4bShim.threshold`: the threshold `[weight x ≥ a]` with no NOT gates.
-/

public section

namespace M4bShim

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MarkovFischer Cslib.BitString

/-- Monotone band circuit. From a circuit `c` computing a monotone function, build a circuit with
no NOT gates that returns the value of `c` on inputs of weight in `[a, a + d]`, `false` below
weight `a`, and `true` above weight `a + d`. Its size is at most
`(n + 1) ^ d * (4 s + 3 W + 5 n² + 4 n + 25)` where `s = c.size` and
`W = windowedInverterBinaryBound n 1`. -/
theorem band {n : ℕ} (c : Circuit signature n 1)
    (hc : Monotone fun x => c.eval interpretation x 0) (a d : ℕ) (hb : a + d ≤ n) :
    ∃ C : Circuit signature n 1,
      C.size ≤ (n + 1) ^ d *
        (4 * c.size + 3 * windowedInverterBinaryBound n 1 + 5 * n ^ 2 + 4 * n + 25) ∧
      C.program.cost notCost = 0 ∧
      ∀ x, C.eval interpretation x 0 =
        bandEval false true a (a + d + 1) (fun y => c.eval interpretation y 0) x := by
  have sep : SparseWindow.Separates (a + d) (fun i : Fin n => ({i} : Finset (Fin n))) := by
    intro x _ i hi
    refine ⟨i, by simp, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [SparseWindow.erase, hi]
    · simp [SparseWindow.erase, hj]
  have h := SparseWindow.maskedWindow c hc (fun i : Fin n => ({i} : Finset (Fin n))) a d hb sep
  have hw : SparseWindow.work n n c.size =
      4 * c.size + 3 * windowedInverterBinaryBound n 1 + 5 * n ^ 2 + 4 * n + 25 := by
    unfold SparseWindow.work SparseWindow.singleCost
    ring
  obtain ⟨C, hs, hn, he⟩ := h.mono (SparseWindow.recurrence n n c.size d)
  exact ⟨C, hw ▸ hs, hn, he⟩

/-- A circuit with no NOT gates computing the threshold `[weight x ≥ a]`, of size at most
`windowedInverterBinaryBound n 1 + 8`. -/
theorem threshold {n : ℕ} (a : ℕ) :
    ∃ C : Circuit signature n 1, C.size ≤ windowedInverterBinaryBound n 1 + 8 ∧
      C.program.cost notCost = 0 ∧ ∀ x, C.eval interpretation x 0 = decide (a ≤ weight x) := by
  obtain ⟨C, hs, hn, he⟩ := SparseWindow.thr (n := n) a
  have hsc : SparseWindow.singleCost n 1 = windowedInverterBinaryBound n 1 + 8 := by
    unfold SparseWindow.singleCost
    ring
  exact ⟨C, hsc ▸ hs, hn, he⟩

end M4bShim
