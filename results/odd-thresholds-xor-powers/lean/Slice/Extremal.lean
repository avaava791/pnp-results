import Slice.Frame
import Slice.Types
import Slice.Normalize
import Slice.Recenter
import Slice.Factor

/-! Unconditional upper bound for every finite first odd equality.
Only the lower bound requires the existence of good inner tables.
Choose an irreducible splitting once per residual orbit and transport it
to every translated occurrence. No uniqueness of splitting is assumed. -/
namespace Slice.Extremal
open Slice.Block Slice.Certificate Slice.ResidualParity Slice.Representatives
open Slice.Types Slice.UpperIntrinsic Slice.CounterFamily

variable {D k n : Nat} {fixed : Bool} {f : Word D → Bool}

/-- This predicate is also meaningful if there are no eligible flats. -/
def Occurs (f : Word D → Bool) (k : Nat) (t : Kind fixed) : Prop :=
  ∃ m, ∃ b : Piece m, ∃ C : Frame.Coordinates fixed b,
    Copy f b ∧ weightOfCopy b = 2*k ∧ t = classify fixed C.d C.F

/-- One fixed decomposition of each representative. -/
noncomputable def pieces (t : Kind fixed) :=
  Classical.choose (Factor.split fixed (funOf t))

noncomputable def names (t : Kind fixed) :=
  (pieces t).map (Catalogue.label (classify fixed))

theorem represents (t : Kind fixed) :
    Same fixed (observe funOf (names t)) (funOf t) := by
  obtain ⟨faith,size,eq,_⟩ := Classical.choose_spec (Factor.split fixed (funOf t))
  exact Types.trans (Normalize.canonical funOf (classify fixed) (normal fixed)
    (pieces t) faith size) (same_of_equiv (Types.sym eq))

theorem unique (t u : Kind fixed)
    (e : Same fixed (observe funOf (names t)) (observe funOf (names u))) : t = u := by
  have h := Types.trans (inverse (represents t)) (Types.trans e (represents u))
  exact (repr_class t).symm.trans ((classify_iff.mpr h).trans (repr_class u))

theorem chart {t : Kind fixed} (occurs : Occurs f k t) :
    Nonempty (Chart f k fixed funOf (names t)) := by
  obtain ⟨m,b,C,cp,eq,rfl⟩ := occurs
  exact C.lift _ _ cp eq (Types.trans (represents _) (normal _ _ _))

theorem use_rep {m : Nat} (b : Piece m) (C : Frame.Coordinates fixed b)
    (eq : weightOfCopy b = 2*k) :
    ∃ ys : List (Piece m),
      ys.map (Catalogue.label (classify fixed)) = names (classify fixed C.d C.F) ∧
      (∀ y ∈ ys, 0 < y.d ∧ (∀ z, ∃ x, y.h x = z) ∧ Coset.Indecomposable y.f ∧
        Nonempty (PartChart.Chart fixed b y)) ∧
      Equivalent fixed (fun x => b.f (b.h x)) (board ys) ∧
      Coset.width ys + 2*dimS (Directions b.f (reach b [])) = 2*k := by
  let t := classify fixed C.d C.F
  obtain ⟨dim,z,v,lin,onto,eval,whole⟩ := C.project (funOf t) (normal fixed C.d C.F)
  obtain ⟨_,size,e,all,sub⟩ := Classical.choose_spec (Factor.split fixed (funOf t))
  obtain ⟨us,tags,each,values,w⟩ := Recenter.transport (classify fixed)
    (fun _ _ _ h => classify_iff.mpr h) (pieces t) all (sub b whole) z lin onto
  refine ⟨us,tags,each,?_,?_⟩
  · rw [funext values]
    exact Types.chain eval (on_affine e (offset lin z))
  · have sw : Coset.width (pieces t) = arity t := size
    rw [w,sw,dim,C.size,eq]

theorem unary (f : Word D → Bool) (fixed : Bool) (k : Nat) :
    Nonempty (Unary f fixed k) := by
  let R := {t : Kind fixed // Occurs f k t}
  refine ⟨⟨R,Kind fixed,arity,funOf,fun t => names t.val,
    fun t => Classical.choice (chart t.property),?_,classify fixed,invariant fixed,?_⟩⟩
  · intro a b eq
    exact Subtype.ext (unique _ _ eq)
  · intro m b copy eq slope _
    obtain ⟨C⟩ := Frame.exists_coords fixed b slope
    exact ⟨⟨classify fixed C.d C.F,m,b,C,copy,eq,rfl⟩,use_rep b C eq⟩

theorem localData (f : Word D → Bool) (fixed : Bool) (k : Nat) :
    Nonempty (Bounds.Local f fixed k) := by
  obtain ⟨U⟩ := unary f fixed k
  exact Representatives.catalogue U

/-- The catalogue is chosen from the table, convention and two-copy
dimension alone. Neither a joint optimum nor a witness length is used. -/
noncomputable def dataOf (f : Word D → Bool) (fixed : Bool) (k : Nat) :=
  Classical.choice (localData f fixed k)

noncomputable def geometry (fixed : Bool) (ref : Sharp.MaxAt f false 2 (2*k)) :=
  Bounds.assembled (dataOf f fixed k) ref

open Slice.OddRank
open scoped Classical

theorem parity (ref : Sharp.MaxAt f false 2 (2*k)) (odd : n%2 = 1) :
    Sharp.Equality f fixed n ↔
    let G := geometry fixed ref
    ∃ ys : List G.R, ys.Sublist G.pool ∧ ys.Nodup ∧ ys.length ≤ n ∧ ys.length%2 = 1 ∧
      addRows (rows G.parts (columns G) ys) = zero (columns G).length :=
  odd_subset_iff (geometry fixed ref) ref odd

/-- Includes odd two-copy dimension, for which both sides are false. -/
theorem finite_iff (f : Word D → Bool) (fixed : Bool) :
    (∃ j, j%2=1 ∧ Sharp.Equality f fixed j) ↔
    ∃ k, ∃ ref : Sharp.MaxAt f false 2 (2*k),
      let G := geometry fixed ref
      let vs := (rows G.parts (columns G) G.pool).map tagged
      rowRank (tagged (zero (columns G).length) :: vs) = rowRank vs := by
  constructor
  · rintro ⟨j,o,m,v,rv,rm,e⟩
    have even : v%2=0 := by
      have h := congrArg (fun y : Nat => y%2) e
      rw [Nat.mul_mod 2 m,Nat.mul_mod j v,o] at h
      simp at h
      omega
    have ref : Sharp.MaxAt f false 2 (2*(v/2)) := by
      rw [show 2*(v/2) = v by omega]
      exact rv
    exact ⟨_,ref,(finite_rank (geometry fixed ref) ref).mp ⟨j,o,m,v,rv,rm,e⟩⟩
  · rintro ⟨k,ref,h⟩
    exact (finite_rank (geometry fixed ref) ref).mpr h

/-- Strong version with the intrinsic two-copy cost 2D-K. -/
theorem first_upper (first : First f fixed n) :
    ∃ K, Sharp.MaxAt f false 2 K ∧ (2*D-K)%2=0 ∧ 2*D-K ≤ D ∧
      n < 8*2^((2*D-K+1)^2 / 8) ∧ n < 8*2^((D+1)^2 / 8) :=
  FlatCodes.intrinsic first (fun _ ref => ⟨geometry fixed ref⟩)

theorem upper (D : Nat) (fixed : Bool) :
    Upper D fixed (8*2^((D+1)^2 / 8)-1) :=
  FlatCodes.upper (fun _ _ ref => ⟨geometry fixed ref⟩)

theorem maximum_upper (D : Nat) (fixed : Bool) :
    ∃ limit, Maximum D fixed limit ∧ limit < 8*2^((D+1)^2 / 8) := by
  obtain ⟨limit,h⟩ := FlatCodes.maximum_exists D fixed
  obtain ⟨f,hf⟩ := h.2
  obtain ⟨_,_,_,_,_,up⟩ := first_upper hf
  exact ⟨limit,h,up⟩

/-- Only the existence of the one-copy counter construction remains.
All counting and the upper bound are independent of this hypothesis. -/
theorem growth {m₀ : Nat}
    (lower : CounterFamily.Geometry m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ D) (hd₀ : 12*m₀ ≤ D) (fixed : Bool) :
    ∃ limit, Maximum D fixed limit ∧
      2^((Interpolate.choose D)^2+1)-1 ≤ limit ∧
      D^2 / 36 ≤ limit.log2 + D * (21 + 7*(D+2).log2) ∧
      D^2 ≤ 144 * limit.log2 ∧ limit < 8*2^((D+1)^2 / 8) :=
  Bounds.extremal lower hm₀ hd hd₀ (fun g t _ => localData g fixed t)

end Slice.Extremal
