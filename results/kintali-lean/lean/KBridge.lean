import Kintali.Asymp
import NC1Bridge

/-!
# Lemma 2.1 in Fortnow's development

Fortnow's `NC1.Bridge.ShortLemma` (Lemma 4.2 of `nexp-nc1-direct-proof.tex`, the same statement
as Kintali's Lemma 2.1) is a `def … : Prop` that is not proved there. It follows from our
`Kintali.short_lemma`, which is stated with Fortnow's own `Exposing` (re-exported in
`Kintali.Basic`).

Consequences proved in Fortnow's files from `ShortLemma` alone:
`NC1.Bridge.splitLemma_of_short` (Lemma 5.1) and `NC1.Bridge.refereeLemma_of_short`.
-/

namespace KBridge
open Finset

variable {Ω A J : Type}

/-- **Lemma 4.2 of Fortnow's paper (= Kintali's Lemma 2.1) holds.** -/
theorem shortLemma : NC1.Bridge.ShortLemma := by
  intro ε hε
  obtain ⟨L₀, h⟩ := Kintali.short_lemma ε hε
  refine ⟨L₀, fun N hN => ?_⟩
  obtain ⟨γ, O, hO, c, h1, h2, h3, h4⟩ := h N hN
  exact ⟨γ, O, hO, c, h1, h2, h3, h4⟩

/-- Lemma 5.1 (simultaneous splitting), from Fortnow's `splitLemma_of_short`. -/
theorem splitLemma : NC1.Level.SplitLemma := NC1.Bridge.splitLemma_of_short shortLemma

end KBridge
