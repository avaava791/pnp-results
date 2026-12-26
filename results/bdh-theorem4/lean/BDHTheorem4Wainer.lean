/-
  Part (d): the right-hand side of Theorem 4 (b) in terms of the Wainer (fast-growing)
  hierarchy, using `GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing`
  (FormalizedFormalLogic/goodstein-independence @ cc0bfad).

  * `fastGrowing_bound_of_condition` : condition (b) ⇒ for some `o < ε₀` (an `ONote` in normal
    form) and all large `k`, every machine `m ≤ k` errs on some `N ≤ F_o(k)`.
  * Conversely, a bound by any `𝗣𝗔`-provably total function gives condition (b)
    (`BDHProvablyTotal.lean`).
  The converse of (d) for every `o < ε₀` would need `𝗣𝗔 ⊢ "F_o is total"`, which is not in
  the pinned dependencies; it is not claimed here.
-/
import BDHMain
import BDHWainer
import BDHWainerConditional

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic ONote

/-- (d, ⇒) for an abstract error relation. -/
theorem fastGrowing_bound_of_condition {Err : ℕ → ℕ → Prop} (h : BDHCondition Err) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ fastGrowing o k, Err m N := by
  obtain ⟨θ, hθ, htot, hsound⟩ := h
  obtain ⟨o, ho, M, hM⟩ :=
    GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing θ hθ htot
  refine ⟨o, ho, M, fun k hk m hm ↦ ?_⟩
  obtain ⟨b, hb, hθb⟩ := hM k hk
  obtain ⟨N, hN, hErr⟩ := hsound k b hθb m hm
  exact ⟨N, hN.trans hb, hErr⟩

/-- **Theorem 4 (d)** (one direction): if `PA₁ ⊢ D`, then for some `o < ε₀` and all large `k`,
every machine `m ≤ k` errs on an input `N ≤ F_o(k)`. -/
theorem bdh_d_of (Err : ℕ → ℕ → Prop) (hErr : PrimrecPred fun p : ℕ × ℕ ↦ Err p.1 p.2)
    (h : PA1Provable (sentenceDOf Err hErr)) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ fastGrowing o k, Err m N :=
  fastGrowing_bound_of_condition ((bdh_b_of Err hErr).mp h)

/-- **Theorem 4 (d)** for the corrected relation `ErrSAT2`. -/
theorem bdh_d (h : PA1Provable sentenceD) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ fastGrowing o k, ErrSAT2 m N :=
  bdh_d_of ErrSAT2 errSAT2_primrec h

/-- The upstream theorem has exactly the statement assumed in `BDHWainerConditional`. -/
theorem wainerStatement_holds : WainerStatement :=
  GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing

end PNPProvability
