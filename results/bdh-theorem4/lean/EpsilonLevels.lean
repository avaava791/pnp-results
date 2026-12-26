/- Make the range of the normal-form notations in the criterion explicit. -/
import BDHReverse
import AlphaCentauri.ToMathlib.ONote.Epsilon0

namespace PNPProvability.WainerPA
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Ordinal

abbrev Index := {α : Ordinal.{0} // α < ε₀}

noncomputable def notationFor (a : Index) : ONote :=
  (ONote.exists_NF_repr_eq a.val a.property).choose

theorem notationFor_spec (a : Index) : (notationFor a).NF ∧ (notationFor a).repr = a.val :=
  (ONote.exists_NF_repr_eq a.val a.property).choose_spec

theorem notationFor_repr (o : ONote) (ho : o.NF) :
    notationFor ⟨o.repr, ho.repr_lt_epsilon0⟩ = o := by
  have spec := notationFor_spec ⟨o.repr, ho.repr_lt_epsilon0⟩
  have := spec.1
  exact ONote.repr_inj.mp spec.2

noncomputable def level (a : Index) : ℕ → ℕ := ONote.fastGrowing (notationFor a)

theorem level_total (a : Index) :
    ArithmeticTheory.ProvablyTotal 𝗣𝗔 (fun v : Fin 1 → ℕ ↦ level a (v 0)) :=
  provably_total (notationFor a)

theorem length_index (E : ℕ → ℕ → Prop) : LengthBound E ↔
    ∃ a : Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k, ∃ N, Nat.size N ≤ level a k ∧ E m N := by
  constructor
  · rintro ⟨o, ho, M, h⟩
    refine ⟨⟨o.repr, ho.repr_lt_epsilon0⟩, M, ?_⟩
    simpa only [level, notationFor_repr o ho] using h
  · rintro ⟨a, M, h⟩
    exact ⟨notationFor a, (notationFor_spec a).1, M, h⟩

theorem reverse_index (a : Index) (M : ℕ)
    (h : ∀ k ≥ M, ∀ m ≤ k, ∃ N, Nat.size N ≤ level a k ∧ ErrSAT2 m N) :
    PAall ⊢ ∼sentenceA :=
  allPA_reverse ((length_index _).mpr ⟨a,M,h⟩)

end PNPProvability.WainerPA
