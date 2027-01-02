module
public import Seven
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Seven
open scoped BigOperators

/-- Integer prices on the two sets of ranks, with a one-unit premium. -/
def leftPrice : Fin 7 → Int := row 1 2 2 3 4 6 7
def rightTwo : Fin 7 → Int := row 0 1 3 4 4 5 6
def rightThree : Fin 7 → Int := row 0 1 2 4 5 5 6

theorem blocked {v : Fin 7 → Int} (b r : Fin 7 → Int)
    (sep : (∑ i, leftPrice i) + (∑ i, b i) > ∑ i, r i)
    (bill : ∀ i j k : Fin 7, v i + (j.val : Int) ≤ k.val →
        leftPrice j + b i ≤ r k) :
    ¬ ∃ s t, Rank.Fits v s t := by
  rintro ⟨s,t,hs,ht,h⟩
  let a : Fin 7 → Fin 7 := fun i => ⟨s i,(h i).1⟩
  let z : Fin 7 → Fin 7 := fun i => ⟨t i,(h i).2.1⟩
  have ha : Function.Injective a := fun i j e => hs i j (congrArg Fin.val e)
  have hz : Function.Injective z := fun i j e => ht i j (congrArg Fin.val e)
  let A := Equiv.ofBijective a ⟨ha,Finite.surjective_of_injective ha⟩
  let Z := Equiv.ofBijective z ⟨hz,Finite.surjective_of_injective hz⟩
  have le : ∑ i, (leftPrice (A i) + b i) ≤ ∑ i, r (Z i) :=
    Finset.sum_le_sum fun i _ => bill i _ _ (h i).2.2
  rw [Finset.sum_add_distrib,A.sum_comp,Z.sum_comp] at le
  exact (not_lt_of_ge le) sep

theorem only {v : Fin 7 → Int} (bad : Bad v) :
    ¬ ∃ s t, Rank.Fits v s t := by
  rcases bad with rfl|rfl|rfl|rfl|rfl
  · exact blocked (row 2 2 2 2 (-3) (-3) (-3)) rightTwo (by decide) (by decide)
  · exact blocked (row 2 2 2 2 (-3) (-3) (-3)) rightTwo (by decide) (by decide)
  · exact blocked (row 3 3 1 (-2) (-2) (-2) (-2)) rightThree (by decide) (by decide)
  · exact blocked (row 3 3 3 (-2) (-2) (-2) (-4)) rightThree (by decide) (by decide)
  · exact blocked (row 2 2 2 2 (-3) (-3) (-3)) rightTwo (by decide) (by decide)

#print axioms blocked
#print axioms only
end Seven
