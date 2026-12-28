import NC1Referee4

/-!
# Kintali, Section 2: the function spaces

The definitions are Fortnow's (`fortnow/ai-papers/nexp-nc1-lean/NC1Referee4.lean`,
Definition 4.1 there), imported, not copied: bits `Bit = ZMod 2`, the spaces `Det α` (the
paper's `[α]`), monomials `mono y S`, degree bounds `Poly C y d`, the free space
`(x, y, w) ∈ F^I × F^J × F^O`, `Vis A = [y, w + A(x,y)]`, `Low d = [x, w] · 𝒫_d(y)`,
`Exposing` and `Good`. They are re-exported in the namespace `Kintali`, so the statements
below are statements about his objects. This file adds a few elementary lemmas.
-/

noncomputable section
namespace Kintali
open Finset

export NC1 (Bit)
export NC1.Referee4 (bit01 prod_bit Det Det.of Det.mul Det.one Det.prod Det.mono mono mono_empty
  mono_union mono_mem_Det Poly Poly.gen Poly.mono_deg span_mul Poly.mul Poly.coef Free fX fY fW
  Vis Low Exposing Good Good.add Good.mono_d good_output exposing_of_good)

theorem bit_mul_self (b : Bit) : b * b = b := by revert b; decide

theorem bit_add_self (b : Bit) : b + b = 0 := by revert b; decide

variable {Ω Ω₀ A A' J : Type}

/-- `[α]` as a subring of the ring of functions. -/
def DetRing (α : Ω → A) : Subring (Ω → Bit) where
  carrier := Det α
  mul_mem' := Det.mul
  one_mem' := Det.one
  add_mem' := (Det α).add_mem
  zero_mem' := (Det α).zero_mem
  neg_mem' := fun {φ} h => by
    have := (Det α).smul_mem (-1) h
    simpa using this

theorem mono_singleton (y : Ω → J → Bit) (j : J) : mono y {j} = fun ω => y ω j := by
  funext ω; simp [mono]

theorem Poly.mul_mono [DecidableEq J] {C : Submodule Bit (Ω → Bit)} {y : Ω → J → Bit}
    {d : ℕ} {p : Ω → Bit} (hp : p ∈ Poly C y d) (S : Finset J) :
    p * mono y S ∈ Poly C y (d + S.card) := by
  refine span_mul _ (fun a ha => ?_) hp
  obtain ⟨φ, hφ, T, hT, rfl⟩ := ha
  rw [mul_assoc, mono_union]
  exact Poly.gen hφ ((card_union_le _ _).trans (by omega))

section Free
variable {I O : Type}

theorem Low.mul [DecidableEq J] {a b : ℕ} {p p' : Free I J O → Bit}
    (hp : p ∈ Low I J O a) (hp' : p' ∈ Low I J O b) : p * p' ∈ Low I J O (a + b) :=
  Poly.mul (fun _ ha _ hb => Det.mul ha hb) hp hp'

theorem Low.mono_deg {a b : ℕ} (h : a ≤ b) : Low I J O a ≤ Low I J O b := Poly.mono_deg h

theorem Low.one : (1 : Free I J O → Bit) ∈ Low I J O 0 := Poly.coef Det.one

theorem Vis.mono_mem (B : (I → Bit) → (J → Bit) → O → Bit) (S : Finset J) :
    mono fY S ∈ Vis B :=
  ⟨fun p => ∏ j ∈ S, p.1 j, fun _ => rfl⟩

theorem Vis.y_mem (B : (I → Bit) → (J → Bit) → O → Bit) (j : J) :
    (fun ω : Free I J O => ω.2.1 j) ∈ Vis B :=
  ⟨fun p => p.1 j, fun _ => rfl⟩

theorem Low.mono_mem [DecidableEq J] (S : Finset J) : mono fY S ∈ Low I J O S.card := by
  have := Poly.gen (C := Det fun ω : Free I J O => (fX ω, fW ω)) (y := fY) (d := S.card)
    (S := S) Det.one le_rfl
  rwa [one_mul] at this

theorem Low.y_mem (j : J) : (fun ω : Free I J O => ω.2.1 j) ∈ Low I J O 1 := by
  classical
  have := Low.mono_mem (I := I) (O := O) ({j} : Finset J)
  rwa [mono_singleton, card_singleton] at this

theorem Low.w_mem (o : O) : (fun ω : Free I J O => ω.2.2 o) ∈ Low I J O 0 :=
  Poly.coef ⟨fun p => p.2 o, fun _ => rfl⟩

/-- Multiplying by `y^S` maps `Vis + Low_d` to `Vis + Low_{d + |S|}`. -/
theorem visLow_mul_mono [DecidableEq J] (B : (I → Bit) → (J → Bit) → O → Bit) {d : ℕ}
    {p : Free I J O → Bit} (hp : p ∈ Vis B ⊔ Low I J O d) (S : Finset J) :
    p * mono fY S ∈ Vis B ⊔ Low I J O (d + S.card) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
  rw [add_mul]
  exact Submodule.add_mem_sup (Det.mul ha (Vis.mono_mem B S)) (Poly.mul_mono hb S)

theorem Good.zero {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} : Good B d 0 := by
  intro S _
  rw [zero_mul]; exact Submodule.zero_mem _

theorem Good.smul {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {φ : Free I J O → Bit}
    (c : Bit) (h : Good B d φ) : Good B d (c • φ) := by
  intro S hS
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (h S hS)

theorem Good.sum {B : (I → Bit) → (J → Bit) → O → Bit} {d : ℕ} {ι : Type} (s : Finset ι)
    (φ : ι → Free I J O → Bit) (h : ∀ i ∈ s, Good B d (φ i)) : Good B d (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Free

end Kintali
