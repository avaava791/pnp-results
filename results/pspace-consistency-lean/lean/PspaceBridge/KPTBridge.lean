import PspaceBridge.PVLang
import PspaceLean.StudentTeacher

/-!
# From KPT witnessing to polynomial-time students

Frontier's KPT Student–Teacher witnessing theorem
(`Cslib.Logic.FO.kpt_student_teacher_witnessing_iff`) applied to the universal theory `pvTrue`
of all polynomial-time functions on binary words yields:

* `pv_kpt_polytime`: if `pvTrue ⊨ ∀x ∃y ∀z φ(x,y,z)` with `φ` quantifier-free, there are `k ≥ 1`
  polynomial-time functions `f i : (x, z₀, …, z_{i-1}) ↦ yᵢ` such that for every `x` and every
  `z₀, …, z_{k-1}` some round `i` has `φ(x, f i (x, z_{<i}), zᵢ)`.
* `pv_kpt_honest`: the same student, played interactively against any honest teacher in the
  standard model, wins in some round.
* `pv_studentGuarantee`: the history-based proposer built from the `f i` satisfies
  `PspaceLean.StudentGuarantee` for `bad c z := ¬ φ(x, c, z)` with round bound `k`
  (vacuously: `k` genuine counterexamples contradict winning).
* `pv_stops_within`: hence (by `PspaceLean.stops_within`) every sound teacher stops within
  `k + 1` queries.

## Remark (on PV₁)

`pvTrue` is the set of *all* universal sentences of `pvLang` true in the standard model
`List Bool`.  Any universal theory `T` in this language that is true in the standard model —
e.g. a formalisation of Cook's PV₁ (whose function symbols denote polynomial-time functions and
whose axioms are universal and true) — is semantically contained in `pvTrue`
(`subset_pvTrue`), hence every model of `pvTrue` is a model of `T` and `T ⊨ ψ` implies
`pvTrue ⊨ ψ` (`pvTrue_models_of_subset`).  So all results below apply to such `T`.
PV₁ itself is not formalised here.
-/

set_option autoImplicit false

namespace PspaceBridge

open Turing.MultiTapeTM Cslib.Encoding FirstOrder Language Cslib.Logic.FO

/-- Valuation `(x, y, z)` for formulas in the KPT variable shape. -/
abbrev kptVal (x y z : BW) : (Unit ⊕ Unit) ⊕ Unit → BW :=
  Sum.elim (Sum.elim (fun _ => x) (fun _ => y)) (fun _ => z)

/-- Consequences of a theory contained in `pvTrue` are consequences of `pvTrue`. -/
theorem pvTrue_models_of_subset {T : pvLang.Theory} (hT : T ⊆ pvTrue) {ψ : pvLang.Sentence}
    (h : Theory.ModelsBoundedFormula.{0, 0, 0} T ψ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue ψ :=
  Theory.models_sentence_iff.mpr fun M =>
    Theory.models_sentence_iff.mp h
      (@Theory.ModelType.of pvLang T M M.struc (Theory.Model.mono M.is_model hT) M.nonempty')

/-- Any universal theory true in the standard model is contained in `pvTrue`. -/
theorem subset_pvTrue {T : pvLang.Theory} [hU : T.IsUniversal] (hstd : BW ⊨ T) :
    T ⊆ pvTrue :=
  fun _ hφ => ⟨hU.isUniversal_of_mem hφ, Theory.realize_sentence_of_mem T hφ⟩

/-- The function on packed inputs `(x, z₀, …, z_{i-1})` computed by round `i` of a student. -/
def studentFun {k : ℕ} (S : StudentTeacherStrategy pvLang k) (i : Fin k)
    (v : Fin (i.val + 1) → BW) : BW :=
  (S.roundTerm i).realize (fun a => v (Sum.elim (fun _ => 0) Fin.succ a))

theorem studentFun_polytime {k : ℕ} (S : StudentTeacherStrategy pvLang k) (i : Fin k) :
    ComputableInPolyTime (studentFun S i) (encTup (i.val + 1)) encBits :=
  term_polytime_reindex (Sum.elim (fun _ => 0) Fin.succ) (S.roundTerm i)

theorem evalRound_eq_studentFun {k : ℕ} (S : StudentTeacherStrategy pvLang k) (x : BW)
    (zs : Fin k → BW) (i : Fin k) :
    S.evalRound x zs i =
      studentFun S i (Fin.cons x fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
  unfold StudentTeacherStrategy.evalRound studentFun
  congr 1
  funext a
  cases a with
  | inl _ => rfl
  | inr j => simp

/-- KPT for `pvTrue`: a winning student strategy in the standard model. -/
theorem pv_kpt_strategy (φ : pvLang.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF)
    (h : Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ)))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ S : StudentTeacherStrategy pvLang k, S.winsIn φ BW := by
  obtain ⟨k, hk, S, hS⟩ := (kpt_student_teacher_witnessing_iff pvLang pvTrue φ hφ).mp h
  exact ⟨k, hk, S, hS pvStd⟩

/-- **KPT witnessing by polynomial-time functions.** -/
theorem pv_kpt_polytime (φ : pvLang.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF)
    (h : Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ)))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW,
      (∀ i, ComputableInPolyTime (f i) (encTup (i.val + 1)) encBits) ∧
      ∀ (x : BW) (zs : Fin k → BW), ∃ i : Fin k,
        φ.Realize (kptVal x
          (f i (Fin.cons x fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩)) (zs i)) := by
  obtain ⟨k, hk, S, hS⟩ := pv_kpt_strategy φ hφ h
  refine ⟨k, hk, studentFun S, studentFun_polytime S, fun x zs => ?_⟩
  obtain ⟨i, hi⟩ := hS x zs
  refine ⟨i, ?_⟩
  rw [evalRound_eq_studentFun] at hi
  exact hi

/-- **KPT against honest interactive teachers**, with polynomial-time student rounds. -/
theorem pv_kpt_honest (φ : pvLang.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF)
    (h : Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ)))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ S : StudentTeacherStrategy pvLang k,
      (∀ i, ComputableInPolyTime (studentFun S i) (encTup (i.val + 1)) encBits) ∧
      (∀ (x : BW) (τ : TeacherStrategy BW k) (i : Fin k),
        (playTranscript S τ x).student i =
          studentFun S i (Fin.cons x fun j : Fin i.val =>
            (playTranscript S τ x).teacher ⟨j.val, lt_trans j.isLt i.isLt⟩)) ∧
      ∀ (x : BW) (τ : TeacherStrategy BW k), τ.IsHonest φ → ∃ i : Fin k,
        φ.Realize (kptVal x ((playTranscript S τ x).student i)
          ((playTranscript S τ x).teacher i)) := by
  obtain ⟨k, hk, S, hS⟩ := pv_kpt_strategy φ hφ h
  refine ⟨k, hk, S, studentFun_polytime S, fun x τ i => ?_,
    (winsIn_iff_forall_honest_teacherStrategy S φ BW).mp hS⟩
  rw [playTranscript_student_eq_evalRound, evalRound_eq_studentFun]

/-- The history-based proposer: with `|ws| < k` counterexamples so far, run round `|ws|` on
`(x, ws)`; afterwards propose anything (here `x`). -/
def historyProposer {k : ℕ} (f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW) (x : BW)
    (ws : List BW) : BW :=
  if h : ws.length < k then
    f ⟨ws.length, h⟩ (Fin.cons x fun j : Fin ws.length => ws[j.val]'j.isLt)
  else x

theorem historyProposer_eq {k : ℕ} (f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW) (x : BW)
    (i : Fin k) (ws : List BW) (hlen : ws.length = i.val) :
    historyProposer f x ws =
      f i (Fin.cons x fun j : Fin i.val => ws[j.val]'(by omega)) := by
  obtain ⟨i, hi⟩ := i
  simp only at hlen
  subst hlen
  unfold historyProposer
  simp only [hi, ↓reduceDIte]

/-- **Bridge to `StudentGuarantee`.** -/
theorem pv_studentGuarantee (φ : pvLang.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF)
    (h : Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ)))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW,
      (∀ i, ComputableInPolyTime (f i) (encTup (i.val + 1)) encBits) ∧
      ∀ x : BW, PspaceLean.StudentGuarantee (fun c z => ¬ φ.Realize (kptVal x c z))
        (historyProposer f x) k := by
  obtain ⟨k, hk, f, hf, hwin⟩ := pv_kpt_polytime φ hφ h
  refine ⟨k, hk, f, hf, fun x ws hlen hbad w => ?_⟩
  exfalso
  let zs : Fin k → BW := fun i => ws.get ⟨i.val, by omega⟩
  obtain ⟨i, hi⟩ := hwin x zs
  have hb := hbad i.val (by omega)
  have heq : historyProposer f x (ws.take i.val) =
      f i (Fin.cons x fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
    rw [historyProposer_eq f x i (ws.take i.val) (by simp; omega)]
    congr 2
    funext j
    simp [zs]
  rw [heq] at hb
  exact hb hi

/-- Consequently every sound teacher (one that only returns genuine counterexamples, and may
stop at any time) stops within `k + 1` queries against the polynomial-time student. -/
theorem pv_stops_within (φ : pvLang.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF)
    (h : Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ)))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW,
      (∀ i, ComputableInPolyTime (f i) (encTup (i.val + 1)) encBits) ∧
      ∀ (x : BW) (teach : BW → Option BW),
        PspaceLean.TeacherSound (fun c z => ¬ φ.Realize (kptVal x c z)) teach →
        (PspaceLean.run (historyProposer f x) teach (k + 1) []).2 = true := by
  obtain ⟨k, hk, f, hf, hG⟩ := pv_studentGuarantee φ hφ h
  exact ⟨k, hk, f, hf, fun x teach hT =>
    PspaceLean.stops_within _ (historyProposer f x) teach k (hG x) hT⟩

end PspaceBridge
