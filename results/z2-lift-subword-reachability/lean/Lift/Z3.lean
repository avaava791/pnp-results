import Mathlib

/-!
# The lift lemma fails for `ZMod 3` labels

With labels in an abelian group `G` (backward traversal subtracts the label), the set of
directed `u → v` walk labels can be strictly smaller than the set of undirected walk labels in
the useful edges. Two parallel edges `u → v` labelled `0` and `1` in `ZMod 3`: directed labels are
`{0, 1}`, but the undirected walk `e₁, e₀⁻¹, e₁` has label `2`. So the argument of
`Lift.directed_iff_useful_undirected` really uses `ZMod 2`.
-/

namespace Lift.Z3

/-- Two vertices; edges `0 → 1` with labels `0` and `1`. -/
def E : Fin 2 → Fin 2 → ZMod 3 → Prop
  | 0, 1, a => a = 0 ∨ a = 1
  | _, _, _ => False

inductive DWalk : Fin 2 → Fin 2 → ZMod 3 → Prop
  | refl (u : Fin 2) : DWalk u u 0
  | tail {u p q : Fin 2} {a b : ZMod 3} : DWalk u p a → E p q b → DWalk u q (a + b)

/-- Undirected walks from `0` (every edge here is useful for `0 → 1`). -/
inductive UWalk : Fin 2 → ZMod 3 → Prop
  | refl : UWalk 0 0
  | fwd {p q : Fin 2} {a b : ZMod 3} : UWalk p a → E p q b → UWalk q (a + b)
  | bwd {p q : Fin 2} {a b : ZMod 3} : UWalk q a → E p q b → UWalk p (a - b)

theorem dwalk_from_zero {q : Fin 2} {a : ZMod 3} (h : DWalk 0 q a) :
    (q = 0 ∧ a = 0) ∨ (q = 1 ∧ (a = 0 ∨ a = 1)) := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | @tail p q a b _ he ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · revert he; fin_cases q <;> simp [E]
    · revert he; fin_cases q <;> simp [E]

theorem directed_labels : ¬ DWalk 0 1 2 := by
  intro h
  rcases dwalk_from_zero h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)

theorem undirected_label_two : UWalk 1 2 := by
  have h1 : UWalk 1 1 := by simpa using UWalk.fwd UWalk.refl (show E 0 1 1 from Or.inr rfl)
  have h2 : UWalk 0 1 := by simpa using UWalk.bwd h1 (show E 0 1 0 from Or.inl rfl)
  have h3 : UWalk 1 (1 + 1) := UWalk.fwd h2 (show E 0 1 1 from Or.inr rfl)
  exact h3

/-- The `ZMod 3` analogue of the lift lemma is false. -/
theorem lift_fails_mod3 : DWalk 0 1 0 ∧ UWalk 1 2 ∧ ¬ DWalk 0 1 2 :=
  ⟨by simpa using DWalk.tail (DWalk.refl 0) (show E 0 1 0 from Or.inl rfl),
   undirected_label_two, directed_labels⟩

end Lift.Z3
