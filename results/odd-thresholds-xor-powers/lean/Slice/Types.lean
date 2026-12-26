import Slice.Representatives

/-! Residual and summand types over all widths. Both use affine
bijections on the input. The allowable output correction is constant
for fixed=true and affine otherwise. -/
namespace Slice.Types
open Slice.Block Slice.ResidualParity Slice.Representatives

variable {d r s : Nat} {fixed : Bool}
    {F : Word d → Bool} {G : Word r → Bool} {H : Word s → Bool}

theorem identity (F : Word d → Bool) : Equivalent fixed F F :=
  ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩

theorem sym {P Q : Word d → Bool} (h : Equivalent fixed P Q) :
    Equivalent fixed Q P :=
  merge h (identity P)

theorem chain {P Q R : Word d → Bool} (a : Equivalent fixed P Q)
    (b : Equivalent fixed Q R) : Equivalent fixed P R :=
  merge (sym a) b

theorem same_of_equiv {P Q : Word d → Bool} (h : Equivalent fixed P Q) :
    Same fixed P Q :=
  ⟨fun x => x,fun _ _ _ => rfl,fun _ _ e => e,fun x => ⟨x,rfl⟩,h⟩

theorem inverse (a : Same fixed F G) : Same fixed G F := by
  obtain ⟨M,hm,inj,onto,e⟩ := a
  obtain ⟨V,v⟩ := Classical.axiomOfChoice onto
  have hv : Aff V := by
    intro x y z
    apply inj
    rw [hm,v,v,v,v]
  refine ⟨V,hv,fun x y h => by rw [← v x,h,v],fun x => ⟨M x,inj _ _ (v _)⟩,?_⟩
  simpa only [v] using sym (on_affine e hv)

theorem trans (a : Same fixed F G) (b : Same fixed G H) : Same fixed F H := by
  obtain ⟨M,hm,inj,onto,e⟩ := a
  obtain ⟨N,hn,inj',onto',e'⟩ := b
  refine ⟨fun x => N (M x),fun x y z => ?_,fun x y h => inj _ _ (inj' _ _ h),?_,
    chain e (on_affine e' hm)⟩
  · dsimp only
    rw [hm,hn]
  · intro y
    obtain ⟨t,ht⟩ := onto' y
    obtain ⟨x,hx⟩ := onto t
    exact ⟨x,(congrArg N hx).trans ht⟩

structure Table where
  d : Nat
  f : Word d → Bool

def orbit (fixed : Bool) (t : Table) (u : Table) := Same fixed t.f u.f

def Kind (fixed : Bool) := { P : Table → Prop // ∃ t, P = orbit fixed t }

def classify (fixed : Bool) (d : Nat) (f : Word d → Bool) : Kind fixed :=
  ⟨orbit fixed ⟨d,f⟩,⟨_,rfl⟩⟩

theorem classify_iff : classify fixed d F = classify fixed r G ↔ Same fixed F G := by
  constructor
  · intro h
    have e := congrArg (fun t : Kind fixed => t.val ⟨r,G⟩) h
    exact Eq.mpr e (same_of_equiv (identity G))
  · intro h
    apply Subtype.ext
    funext t
    exact propext ⟨trans (inverse h),trans h⟩

noncomputable def repr (t : Kind fixed) := Classical.choose t.property
noncomputable def arity (t : Kind fixed) := (repr t).d
noncomputable def funOf (t : Kind fixed) : Word (arity t) → Bool := (repr t).f

theorem repr_class (t : Kind fixed) : classify fixed (arity t) (funOf t) = t :=
  Subtype.ext (Classical.choose_spec t.property).symm

theorem normal (fixed : Bool) (n : Nat) (f : Word n → Bool) :
    Same fixed (funOf (classify fixed n f)) f :=
  classify_iff.mp (repr_class _)

theorem invariant (fixed : Bool) : Catalogue.Invariant fixed (classify fixed) := by
  intro n b c same
  obtain ⟨M,lin,inj,onto,second,const⟩ := same
  apply classify_iff.mpr
  refine ⟨M,fun x y z => by rw [lin.add,lin.add],inj,onto,?_,?_⟩
  · intro x y z
    have bit : ∀ a b c d e g h i : Bool,
        ((a ^^ b ^^ (c ^^ d)) ^^ ((e ^^ g) ^^ (h ^^ i))) =
        ((a ^^ c ^^ (e ^^ h)) ^^ ((b ^^ d) ^^ (g ^^ i))) := by decide
    have h := second x y z
    simp only [mixed,deriv] at h ⊢
    rw [bit] at h
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ h
  · intro flag x
    rw [lin.z]
    exact const flag x

end Slice.Types
