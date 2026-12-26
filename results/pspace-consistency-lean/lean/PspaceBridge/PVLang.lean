import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Protocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# A first-order language of all polynomial-time functions on binary words

* `encTup n`: an encoding of `n`-tuples of binary words, built from frontier's framed pair
  encoding `encProd encBits _`.  Projections and tupling are polynomial time.
* `pvLang`: the language whose `n`-ary function symbols are the polynomial-time functions
  `(Fin n → List Bool) → List Bool` (no relation symbols; equality is built in).
* `pvTrue`: the universal theory of the standard model `List Bool`, i.e. all universal sentences
  true in `List Bool`.
* `term_polytime`: every `pvLang`-term denotes a polynomial-time function of its variables.
-/

set_option autoImplicit false

namespace PspaceBridge

open Turing.MultiTapeTM Cslib.Encoding FirstOrder Language

/-- Binary words. -/
abbrev BW := List Bool

/-! ### Tuple encoding -/

/-- Split an `(n+1)`-tuple into its head and tail. -/
def tupEquiv (n : ℕ) : (Fin (n + 1) → BW) ≃ BW × (Fin n → BW) where
  toFun v := (v 0, Fin.tail v)
  invFun p := Fin.cons p.1 p.2
  left_inv v := Fin.cons_self_tail v
  right_inv p := by simp

/-- Encoding of `n`-tuples of binary words: the empty word for `n = 0`, and the framed pair of
the head (raw bits) and the encoded tail otherwise. -/
def encTup : (n : ℕ) → (Fin n → BW) ↪ List Bool
  | 0 => ⟨fun _ => [], fun a b _ => Subsingleton.elim a b⟩
  | n + 1 => (tupEquiv n).toEmbedding.trans (encProd encBits (encTup n))

theorem encTup_succ_apply (n : ℕ) (v : Fin (n + 1) → BW) :
    encTup (n + 1) v = encProd encBits (encTup n) (tupEquiv n v) := rfl

/-- Changing the input along a map that preserves the encoded word. -/
theorem polyTime_precomp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} (e : α → β) (he : ∀ a, encB (e a) = encA a) {g : β → γ}
    (hg : ComputableInPolyTime g encB encC) :
    ComputableInPolyTime (fun a => g (e a)) encA encC :=
  hg.comp (ComputableInPolyTime.of_eq he)

/-- Projections out of encoded tuples are polynomial time. -/
theorem encTup_proj : ∀ {n : ℕ} (i : Fin n),
    ComputableInPolyTime (fun v : Fin n → BW => v i) (encTup n) encBits
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact polyTime_precomp (tupEquiv n) (fun _ => rfl)
        (ComputableInPolyTime.fst encBits (encTup n))
    · have h := (encTup_proj j).comp (ComputableInPolyTime.snd encBits (encTup n))
      exact polyTime_precomp (tupEquiv n) (fun _ => rfl) h

/-- Tupling of polynomial-time functions is polynomial time. -/
theorem encTup_tuple {α : Type} {encIn : α ↪ List Bool} : ∀ {n : ℕ} (g : Fin n → α → BW),
    (∀ i, ComputableInPolyTime (g i) encIn encBits) →
    ComputableInPolyTime (fun a i => g i a) encIn (encTup n)
  | 0, g, _ => by
    have : (fun a (i : Fin 0) => g i a) = fun _ => Fin.elim0 := by
      funext a i; exact i.elim0
    rw [this]
    exact ComputableInPolyTime.const _
  | n + 1, g, hg => by
    have hrest := encTup_tuple (fun i : Fin n => g i.succ) (fun i => hg i.succ)
    have hpair := ComputableInPolyTime.prod (hg 0) hrest
    have hinv : ComputableInPolyTime (tupEquiv n).symm (encProd encBits (encTup n))
        (encTup (n + 1)) :=
      ComputableInPolyTime.of_eq (fun p => by
        rw [encTup_succ_apply, Equiv.apply_symm_apply])
    have h := hinv.comp hpair
    have heq : (fun a (i : Fin (n + 1)) => g i a) =
        (tupEquiv n).symm ∘ (fun a => (g 0 a, fun i : Fin n => g i.succ a)) := by
      funext a i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [heq]
    exact h

/-! ### The language and its standard model -/

/-- The language of all polynomial-time functions on binary words. -/
def pvLang : Language.{0, 0} where
  Functions n := {f : (Fin n → BW) → BW // ComputableInPolyTime f (encTup n) encBits}
  Relations _ := Empty

/-- The standard structure on binary words. -/
instance pvStructure : pvLang.Structure BW where
  funMap f v := f.1 v
  RelMap r _ := Empty.elim r

@[simp] theorem pv_funMap {n : ℕ} (f : pvLang.Functions n) (v : Fin n → BW) :
    Structure.funMap f v = f.1 v := rfl

/-- The true universal theory of the standard model: all universal sentences true in
`List Bool`. -/
def pvTrue : pvLang.Theory := {φ | φ.IsUniversal ∧ BW ⊨ φ}

instance pvTrue_isUniversal : pvTrue.IsUniversal := ⟨fun _ h => h.1⟩

instance pvTrue_model : BW ⊨ pvTrue := ⟨fun _ h => h.2⟩

/-- The standard model as a bundled model of `pvTrue`, in universe `0`. -/
def pvStd : pvTrue.ModelType.{0, 0, 0} := Theory.ModelType.of pvTrue BW

/-! ### Terms are polynomial time -/

/-- Every `pvLang`-term denotes a polynomial-time function, for any assignment of its variables
to positions of an encoded tuple. -/
theorem term_polytime_reindex {α : Type} {m : ℕ} (σ : α → Fin m) (t : pvLang.Term α) :
    ComputableInPolyTime (fun v : Fin m → BW => t.realize (fun a => v (σ a)))
      (encTup m) encBits := by
  induction t with
  | var a => exact encTup_proj (σ a)
  | func f ts ih =>
    have h := f.2.comp (encTup_tuple (fun i (v : Fin m → BW) => (ts i).realize (fun a => v (σ a))) ih)
    exact h

/-- Every `pvLang`-term in the variables `Fin m` is a polynomial-time function. -/
theorem term_polytime {m : ℕ} (t : pvLang.Term (Fin m)) :
    ComputableInPolyTime (fun v : Fin m → BW => t.realize v) (encTup m) encBits :=
  term_polytime_reindex id t

end PspaceBridge
