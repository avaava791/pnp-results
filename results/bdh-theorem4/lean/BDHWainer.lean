/-
  BDHWainer: Steps 1 and 3 of the earlier single-file version (see `BDHCore.lean`), on top of
  `BDHCore`.  Part (d) is in `BDHTheorem4Wainer.lean`.
-/
import BDHCore
import GoodsteinPA.WainerGeneral

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.ArithmeticTerm ONote

/-- Step 1: generic wrapper. -/
theorem wainer_bound_of_sigma1_definition
    (Err : ℕ → ℕ → Prop)
    (φ : Semisentence ℒₒᵣ 2) (hφ : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 φ)
    (hdef : ∀ N m, (ℕ ⊧/![N, m] φ) ↔ Err m N)
    (h : 𝗣𝗔 ⊢ ↑(∀¹ ∃¹ φ : Sentence ℒₒᵣ)) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ m, M ≤ m → ∃ N ≤ fastGrowing o m, Err m N := by
  obtain ⟨o, ho, M, hM⟩ :=
    GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing φ hφ h
  exact ⟨o, ho, M, fun m hm => by
    obtain ⟨N, hN, hφN⟩ := hM m hm
    exact ⟨N, hN, (hdef N m).1 hφN⟩⟩

/-- Step 3: if PA proves this Π₂ form of P≠NP, counterexamples are bounded by some f_o, o<ε₀. -/
theorem pa_proves_PneNP_gives_counterexample_bound
    (h : 𝗣𝗔 ⊢ ↑(∀¹ ∃¹ errSATDef : Sentence ℒₒᵣ)) :
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ m, M ≤ m → ∃ N ≤ fastGrowing o m, ErrSAT m N :=
  wainer_bound_of_sigma1_definition ErrSAT errSATDef errSATDef_sigma1 errSATDef_spec h

end PNPProvability
