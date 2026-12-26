/-
  Part (d) with the upstream theorem as a hypothesis.

  `GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing`
  (goodstein-independence @ cc0bfad, GoodsteinPA/WainerGeneral.lean:236–240).  Here its statement
  is copied verbatim as the hypothesis `W`, so that the composition giving (d) is checked without
  the upstream library.  `BDHTheorem4Wainer.lean` is the same argument with `W` replaced by the
  upstream theorem, which this project builds; `wainerStatement_holds` discharges `W`.
-/
import BDHMain
import Mathlib.SetTheory.Ordinal.Notation

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic ONote

/-- The statement of the upstream Wainer-type theorem (copied from WainerGeneral.lean:236–240). -/
def WainerStatement : Prop :=
  ∀ (φ : Semisentence ℒₒᵣ 2) (_hφ : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 φ)
    (_h : 𝗣𝗔 ⊢ ↑(∀¹ ∃¹ φ : Sentence ℒₒᵣ)),
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ m, M ≤ m →
      ∃ N ≤ fastGrowing o m, ℕ ⊧/![N, m] φ

/-- (d, ⇒) for an abstract error relation, given the upstream theorem. -/
theorem fastGrowing_bound_of_condition' (W : WainerStatement) {Err : ℕ → ℕ → Prop}
    (h : BDHCondition Err) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ fastGrowing o k, Err m N := by
  obtain ⟨θ, hθ, htot, hsound⟩ := h
  obtain ⟨o, ho, M, hM⟩ := W θ hθ htot
  refine ⟨o, ho, M, fun k hk m hm ↦ ?_⟩
  obtain ⟨b, hb, hθb⟩ := hM k hk
  obtain ⟨N, hN, hErr⟩ := hsound k b hθb m hm
  exact ⟨N, hN.trans hb, hErr⟩

/-- **Theorem 4 (d)** for `ErrSAT2`, given the upstream theorem. -/
theorem bdh_d' (W : WainerStatement) (h : PA1Provable sentenceD) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ fastGrowing o k, ErrSAT2 m N :=
  fastGrowing_bound_of_condition' W (bdh_b.mp h)

end PNPProvability
