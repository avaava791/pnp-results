/-
  Transfer from the input number used for arithmetization to the number
  of bits actually presented to the typed multi-tape machine.
  The transfer applies to any failure relation. Its arithmetization is
  a separate obligation and needs the primitive recursive predicate.
-/
import MultiInput
import EpsilonLevels

namespace MultiBridge
open PNPProvability FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

def Errors (fail : ℕ → PNP.Formula → Prop) (m N : ℕ) : Prop :=
  fail m (TypedCNF.decode N)

def BitErrors (fail : ℕ → PNP.Formula → Prop) (m n : ℕ) : Prop :=
  ∃ φ : PNP.Formula, (PNP.encodeCNF φ).length = n ∧ fail m φ

def Envelope (fail : ℕ → PNP.Formula → Prop) : Prop :=
  ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
    ∃ φ : PNP.Formula, (PNP.encodeCNF φ).length ≤ WainerPA.level a k ∧ fail m φ

private theorem scale_total {f : (Fin 1 → ℕ) → ℕ}
    (hf : ArithmeticTheory.ProvablyTotal 𝗣𝗔 f) (c : ℕ) :
    ArithmeticTheory.ProvablyTotal 𝗣𝗔 (fun v ↦ c * f v) := by
  let g : List.Vector ℕ 1 → ℕ := fun v ↦ c * v.get 0
  have gpr : Primrec g :=
    Primrec.nat_mul.comp (Primrec.const c) (Primrec.vector_get.comp .id (.const 0))
  have gp := (provablyTotal_of_primrec gpr).mono
      (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  simpa [g, List.Vector.get_ofFn] using gp.comp (h := fun _ ↦ f) (fun _ ↦ hf)

private theorem reencode_total {f : (Fin 1 → ℕ) → ℕ}
    (hf : ArithmeticTheory.ProvablyTotal 𝗣𝗔 f) :
    ArithmeticTheory.ProvablyTotal 𝗣𝗔 (fun v ↦ 2 ^ (2 * f v)) := by
  have hp := exp2_provablyTotal.mono (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  simpa [List.Vector.get_ofFn] using hp.comp
    (h := fun _ ↦ fun v ↦ 2 * f v) (fun _ ↦ scale_total hf 2)

/-- PA-provable bounds compose with both conversions. No minimal ordinal
    is claimed to be preserved, nor is the input number the clock length. -/
theorem transfer (fail : ℕ → PNP.Formula → Prop) :
    BDHCondition (Errors fail) ↔ BDHCondition (BitErrors fail) := by
  constructor
  · intro h
    obtain ⟨f,hf,hb⟩ := condition_iff_provablyTotal_bound.mp h
    refine condition_of_provablyTotal_bound (scale_total hf 5) ?_
    intro k m hm
    obtain ⟨N,hN,bad⟩ := hb k m hm
    have hs : Nat.size N ≤ f ![k] := Nat.size_le.mpr (lt_of_le_of_lt hN Nat.lt_two_pow_self)
    exact ⟨_,(TypedCNF.decode_bound N).trans (Nat.mul_le_mul_left 5 hs),
      TypedCNF.decode N,rfl,bad⟩
  · intro h
    obtain ⟨f,hf,hb⟩ := condition_iff_provablyTotal_bound.mp h
    refine condition_of_provablyTotal_bound (reencode_total hf) ?_
    intro k m hm
    obtain ⟨n,hn,φ,hφ,bad⟩ := hb k m hm
    have hs := (TypedCNF.encode_bounds φ).1.trans (Nat.mul_le_mul_left 2 (hφ.le.trans hn))
    refine ⟨TypedCNF.encode φ, (Nat.size_le.mp hs).le, ?_⟩
    simpa only [Errors, TypedCNF.decode_encode] using bad

/-- Conversion of ordinal notation and exact quantifier rearrangement.
    The bound here is on the length of PNP.encodeCNF, for all rows m ≤ k. -/
theorem envelope_iff (fail : ℕ → PNP.Formula → Prop) :
    Envelope fail ↔ CodeBound (BitErrors fail) := by
  constructor
  · rintro ⟨a,M,h⟩
    refine ⟨WainerPA.notationFor a, (WainerPA.notationFor_spec a).1, M, ?_⟩
    intro k hk m hm
    obtain ⟨φ,hφ,bad⟩ := h k hk m hm
    exact ⟨_,hφ,φ,rfl,bad⟩
  · rintro ⟨o,ho,M,h⟩
    refine ⟨⟨o.repr,ho.repr_lt_epsilon0⟩,M,?_⟩
    intro k hk m hm
    obtain ⟨n,hn,φ,hφ,bad⟩ := h k hk m hm
    refine ⟨φ,?_,bad⟩
    simpa only [WainerPA.level, WainerPA.notationFor_repr o ho, hφ] using hn

end MultiBridge
