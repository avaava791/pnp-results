/-
The student–teacher interaction used in the BPP part of Theorem A* (see the manuscript).

From a proof of `∀n ∃C ∀w φ(n,C,w)` one extracts (by KPT for PV₁, or Herbrandisation plus
relativised witnessing for S¹₂) a student that, against ANY sequence of genuine counterexamples,
proposes a candidate with no counterexample within `k` rounds. In this file that extraction
enters only as the hypothesis `StudentGuarantee`; `PspaceBridge.pv_studentGuarantee` derives it
for the true universal theory `pvTrue` from cslib-frontier's KPT witnessing theorem.

We prove: against any teacher that only ever returns genuine counterexamples (and may stop at
any time, e.g. when random sampling finds nothing), the interaction stops within `k + 1` queries.
This is the step "the student cannot run past its round bound without the teacher stopping".
-/
import Mathlib.Data.List.Basic

namespace PspaceLean

variable {Cand Chk : Type*}

/-- The student's guarantee: after any list of genuine counterexamples of length `≥ k`, the
proposed candidate has no counterexample.  (`bad c w` means `w` refutes candidate `c`.) -/
def StudentGuarantee (bad : Cand → Chk → Prop) (propose : List Chk → Cand) (k : ℕ) : Prop :=
  ∀ ws : List Chk, k ≤ ws.length →
    (∀ i (hi : i < ws.length), bad (propose (ws.take i)) (ws.get ⟨i, hi⟩)) →
    ∀ w, ¬ bad (propose ws) w

/-- A teacher is sound if every counterexample it returns is genuine. -/
def TeacherSound (bad : Cand → Chk → Prop) (teach : Cand → Option Chk) : Prop :=
  ∀ c w, teach c = some w → bad c w

/-- Run the interaction for `fuel` rounds; returns the list of counterexamples collected and
whether the teacher has stopped. -/
def run (propose : List Chk → Cand) (teach : Cand → Option Chk) :
    ℕ → List Chk → List Chk × Bool
  | 0, ws => (ws, false)
  | fuel + 1, ws =>
    match teach (propose ws) with
    | none => (ws, true)
    | some w => run propose teach fuel (ws ++ [w])

/-- Invariant: every collected counterexample refutes the candidate proposed at that time. -/
def Genuine (bad : Cand → Chk → Prop) (propose : List Chk → Cand) (ws : List Chk) : Prop :=
  ∀ i (hi : i < ws.length), bad (propose (ws.take i)) (ws.get ⟨i, hi⟩)

lemma genuine_append (bad : Cand → Chk → Prop) (propose : List Chk → Cand) (ws : List Chk)
    (w : Chk) (hws : Genuine bad propose ws) (hw : bad (propose ws) w) :
    Genuine bad propose (ws ++ [w]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases h : i < ws.length
  · have e1 : (ws ++ [w]).take i = ws.take i := List.take_append_of_le_length (Nat.le_of_lt h)
    have e2 : (ws ++ [w]).get ⟨i, by simp; omega⟩ = ws.get ⟨i, h⟩ := by
      simp [List.getElem_append_left h]
    rw [e1, e2]; exact hws i h
  · have hi' : i = ws.length := by omega
    subst hi'
    have e1 : (ws ++ [w]).take ws.length = ws := by simp
    have e2 : (ws ++ [w]).get ⟨ws.length, by simp⟩ = w := by simp
    rw [e1, e2]; exact hw

/-- Main lemma: starting from genuine counterexamples `ws`, with fuel `k + 1 - ws.length`
the teacher stops (as long as `ws.length ≤ k`). -/
theorem run_stops (bad : Cand → Chk → Prop) (propose : List Chk → Cand) (teach : Cand → Option Chk)
    (k : ℕ) (hS : StudentGuarantee bad propose k) (hT : TeacherSound bad teach) :
    ∀ m (ws : List Chk), ws.length + m = k + 1 → Genuine bad propose ws →
      (run propose teach m ws).2 = true := by
  intro m
  induction m with
  | zero =>
    intro ws hlen hgen
    -- ws.length = k + 1 > k: impossible to be here without the teacher having stopped earlier;
    -- but the guarantee says the proposal at length ≥ k has no counterexample, contradiction is
    -- avoided because we never call with m = 0 from the top level; handle it via the guarantee.
    exfalso
    have hk : k ≤ ws.length := by omega
    -- the last collected counterexample refutes the proposal at length ws.length - 1 ≥ k
    have hpos : 0 < ws.length := by omega
    have hlast := hgen (ws.length - 1) (by omega)
    have hk' : k ≤ (ws.take (ws.length - 1)).length := by simp; omega
    have hgen' : Genuine bad propose (ws.take (ws.length - 1)) := by
      intro i hi
      have hi2 : i < ws.length := by simp at hi; omega
      have e1 : (ws.take (ws.length - 1)).take i = ws.take i := by
        rw [List.take_take]; congr 1; simp at hi; omega
      have e2 : (ws.take (ws.length - 1)).get ⟨i, hi⟩ = ws.get ⟨i, hi2⟩ := by
        simp [List.getElem_take]
      rw [e1, e2]; exact hgen i hi2
    exact hS _ hk' hgen' _ hlast
  | succ m ih =>
    intro ws hlen hgen
    simp only [run]
    cases h : teach (propose ws) with
    | none => rfl
    | some w =>
      simp only
      exact ih (ws ++ [w]) (by simp; omega) (genuine_append bad propose ws w hgen (hT _ _ h))

/-- From the empty history, the teacher stops within `k + 1` queries. -/
theorem stops_within (bad : Cand → Chk → Prop) (propose : List Chk → Cand)
    (teach : Cand → Option Chk) (k : ℕ)
    (hS : StudentGuarantee bad propose k) (hT : TeacherSound bad teach) :
    (run propose teach (k + 1) []).2 = true :=
  run_stops bad propose teach k hS hT (k + 1) [] (by simp) (by intro i hi; simp at hi)

end PspaceLean
