import Mathlib

/-!
# Conjecture 4 of Filmus–Hirsch–Kurz–Ihringer–Riazanov–Smal–Vinyals, case n = 4
(arXiv:2212.14685v4, §3.2)

"Conjecture 4: If n ≥ 3 then for all q ≥ 2, the minimal size of a tight irreducible subcube
partition of {0, . . . , q − 1}^n is (n − 1)q(q − 1) + 1."

The paper proves the upper bound for all n, q (Theorem 3.3), the case n = 3 (via Lemma 3.6),
and reports a computer verification for n = 4, q ≤ 6. This file fixes n = 4: the claim is
that every tight irreducible subcube partition of {0, …, q − 1}^4 has at least
3q(q − 1) + 1 parts.
Definitions follow Definitions 2.2, 2.3 and 3.1 of the paper.
-/

namespace Subcube

/-- A subcube of `{0,…,q−1}^n`: each coordinate is fixed (`some b`) or free (`none` = ∗). -/
abbrev Cube (q n : ℕ) := Fin n → Option (Fin q)

/-- The set of points of a subcube. -/
def Cube.pts {q n : ℕ} (s : Cube q n) : Set (Fin n → Fin q) :=
  {x | ∀ i, s i = none ∨ s i = some (x i)}

/-- `F` is a subcube partition: its subcubes are pairwise disjoint and cover the cube. -/
def IsPartition {q n : ℕ} (F : Finset (Cube q n)) : Prop :=
  (∀ s ∈ F, ∀ t ∈ F, s ≠ t → Disjoint s.pts t.pts) ∧ ∀ x, ∃ s ∈ F, x ∈ s.pts

/-- Reducible (Definition 2.2): some `G ⊆ F` with `1 < |G| < |F|` has a subcube as its union. -/
def Reducible {q n : ℕ} (F : Finset (Cube q n)) : Prop :=
  ∃ G ⊆ F, 1 < G.card ∧ G.card < F.card ∧ ∃ c : Cube q n, c.pts = ⋃ s ∈ G, s.pts

/-- Tight (Definition 2.3): every coordinate is mentioned by some subcube. -/
def Tight {q n : ℕ} (F : Finset (Cube q n)) : Prop := ∀ i : Fin n, ∃ s ∈ F, s i ≠ none

end Subcube

open Subcube

/-- Positive answer for n = 4: the lower bound of Conjecture 4 holds for every q. -/
def QPos : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ F : Finset (Cube q 4), IsPartition F → ¬ Reducible F → Tight F →
    3 * q * (q - 1) + 1 ≤ F.card

/-- Negative answer: for some q ≥ 2 there is a smaller tight irreducible partition. -/
def QNeg : Prop := ¬ QPos
