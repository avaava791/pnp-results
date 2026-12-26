import Slice.UnionBound
import Slice.Packed
import Slice.Cost
import Slice.WidthTest

/-! A failure need only imply its parity equations. The equations can
depend on the description of the failure. It is enough that each one can
be varied separately with the other chosen values held fixed. -/
namespace Slice.FailureRows
open Slice.Block Slice.Representatives

variable {N t s : Nat}

inductive UnitBit : {n : Nat} → Word n → Prop
  | head (n : Nat) : UnitBit (.cons true (zero n))
  | tail {n : Nat} {x : Word n} : UnitBit x → UnitBit (.cons false x)

theorem generate {L : Word N → Word t} (lin : Lin L)
    (pivots : ∀ e, UnitBit e → ∃ x, L x = e) (y : Word t) : ∃ x, L x = y := by
  suffices ∀ r, ∀ (u : Word r → Word t), Lin u →
      (∀ e, UnitBit e → UnitBit (u e)) → ∀ a, ∃ x, L x = u a from
    this t (fun a => a) ⟨rfl,fun _ _ => rfl⟩ (fun _ h => h) y
  intro r
  induction r with
  | zero =>
    intro u hu _ a
    cases a
    exact ⟨zero _,lin.z.trans hu.z.symm⟩
  | succ r ih =>
    intro u hu units a
    cases a with
    | cons b v =>
      let z : Word r → Word (r+1) := fun w => .cons false w
      have l : Lin z := ⟨rfl,fun _ _ => rfl⟩
      obtain ⟨x,hx⟩ := ih _ (Realize.compose l hu) (fun _ h => units _ (.tail h)) v
      cases b
      · exact ⟨x,hx⟩
      obtain ⟨w,hw⟩ := pivots _ (units _ (.head r))
      refine ⟨xorWord w x,?_⟩
      rw [lin.add,hx,hw,← hu.add]
      simp [z,xorWord]

def Pivots (t : Nat) (bad : Word N → Prop) : Prop :=
  (∃ x, bad x) → ∃ V : Word N → Word t, Aff V ∧
    (∀ e, UnitBit e → ∃ x y, xorWord (V x) (V y) = e) ∧
    ∀ x y, bad x → bad y → V x = V y

theorem rank {bad : Word N → Prop} (rows : Pivots t bad) (live : ∃ x, bad x) :
    ∃ L : Word N → Word t, Lin L ∧ (∀ y, ∃ u, L u = y) ∧
      ∀ x y, bad x → bad y → L x = L y := by
  obtain ⟨V,aff,ind,eq⟩ := rows live
  let L := fun x => xorWord (V (zero N)) (V x)
  have diff (x y) : L (xorWord x y) = xorWord (V x) (V y) := by
    have e := aff x y (zero N)
    rw [add0] at e
    unfold L
    rw [e,comm (V (zero N)),cancel]
  have lin : Lin L := by
    refine ⟨selfAdd _,fun x y => ?_⟩
    rw [diff]
    unfold L
    rw [shuffle,selfAdd,zeroAdd]
  refine ⟨L,lin,generate lin ?_,fun x y hx hy => congrArg (xorWord _) (eq x y hx hy)⟩
  intro e he
  obtain ⟨x,y,h⟩ := ind e he
  exact ⟨xorWord x y,(diff _ _).trans h⟩

theorem successful (gap : s < t) (bad : Word s → Word N → Prop)
    (rows : ∀ c, Pivots t (bad c)) : ∃ x, ∀ c, ¬bad c x :=
  UnionBound.avoid gap bad (fun c => rank (rows c))

open Slice.Layers Slice.MachineColour Slice.CounterFamily

/-- The table bits range over every assignment. The atlas (a chart
for a single edge) need not be common to different assignments.
Only local tests are requested on assignments avoiding bad descriptions.
No prior successful choice of tables is supplied. -/
structure Blueprint {α : Type} (T : α → α) (a g : α) (q h s t : Nat) where
  N : Nat
  candidate : Word N → Word (6*q) → Bool
  bad : Word s → Word N → Prop
  checks : ∀ c, Pivots t (bad c)
  edges : ∀ x, ∃ H : V α → Word q → Bool,
    Realize.EdgeAtlas T a g (candidate x) H (2*q)
  tests : ∀ x, (∀ c, ¬bad c x) → ∃ A : Tables α q,
    Charts.Whole A (candidate x) ∧ Charts.Core T a g A h (candidate x)

def Construction (m : Nat) :=
  Blueprint (step m) (start m) (goal m) (blockWidth m) (Interpolate.h m)
    (20 * Interpolate.width m * (Interpolate.h m+1)) (2^(Interpolate.h m-3))

theorem instantiate {m₀ : Nat} (build : ∀ m, m₀ ≤ m → Nonempty (Construction m)) :
    CounterFamily.Geometry m₀ := by
  intro m hm
  obtain ⟨C⟩ := build m hm
  obtain ⟨x,hx⟩ := successful (Interpolate.probability_exponents m) C.bad C.checks
  obtain ⟨A,w,c⟩ := C.tests x hx
  obtain ⟨H,legal⟩ := C.edges x
  exact ⟨C.candidate x,A,H,w,c,legal⟩

theorem growth {m₀ D : Nat} (build : ∀ m, m₀ ≤ m → Nonempty (Construction m))
    (hm₀ : 1 ≤ m₀) (hd : 65536 ≤ D) (hd₀ : 12*m₀ ≤ D) (fixed : Bool) :
    ∃ M, Cost.Maximum D fixed M ∧
      2^((Interpolate.choose D)^2+1)-1 ≤ M ∧
      D^2 / 36 ≤ M.log2 + D * (21 + 7*(D+2).log2) ∧
      D^2 ≤ 144 * M.log2 ∧ M < 8*2^((D+1)^2 / 8) :=
  Cost.growth (instantiate build) hm₀ hd hd₀ fixed

open Lean.Grind
variable {K α : Type} [Field K] {q p h ℓ n : Nat} {T : α → α} {a g : α} {A : Tables α q}
  (B : Packed.Basis K p) (test : K → List Bool → Bool) (bits : K → Word (6*q) → Bool)

/-- Each verifier rejection has a short description with many
independently variable parity constraints on the seed. This suffices
for the existence of a successful seed. -/
structure Design (T : α → α) (a g : α) (A : Tables α q) (ℓ h : Nat) : Prop where
  hh : 2 ≤ h
  hq : 2*h ≤ q
  big : 4 < q
  failures : ∃ s t, s < t ∧ ∃ bad : Word s → Word p → Prop,
    (∀ c, Pivots t (bad c)) ∧
    ∀ x l, l.length = ℓ → test (B.read x) l = false → ∃ c, bad c x
  tests : ∀ s, (∀ l : List Bool, l.length = ℓ → test s l = true) →
    Charts.Whole A (bits s) ∧ Charts.Core T a g A h (bits s)
  atlas : ∀ s, ∃ H : V α → Word q → Bool, Realize.EdgeAtlas T a g (bits s) H (2*q)

variable (design : Design B test bits T a g A ℓ h)
include design

theorem inner : Packed.Inner test bits T a g A ℓ h := by
  refine ⟨design.hh,design.hq,design.big,design.tests,?_⟩
  obtain ⟨_,_,gap,bad,rows,covers⟩ := design.failures
  obtain ⟨x,hx⟩ := successful gap bad rows
  obtain ⟨H,chart⟩ := design.atlas (B.read x)
  refine ⟨B.read x,H,?_,chart⟩
  intro l hl
  cases e : test (B.read x) l with
  | true => rfl
  | false =>
    obtain ⟨c,hc⟩ := covers _ _ hl e
    exact (hx c hc).elim

variable [DecidableEq K] [IsCharP K 2]

theorem transfer (pad : 6*q+3 ≤ p) (fixed : Bool) :
    Transfer.Interface T a g (Sharp.Equality (Packed.compute B test bits ℓ) fixed) :=
  Packed.transfer B test bits pad (inner B test bits design) fixed

theorem threshold (pad : 6*q+3 ≤ p) (fixed : Bool)
    (fix : T g = g) (hit : TraceLength.First T a g n) :
    Cost.First (Packed.compute B test bits ℓ) fixed (2*max n 1+1) :=
  (Cost.first_iff _ _ _).mpr (Packed.threshold B test bits pad
    (inner B test bits design) fixed fix hit)

end Slice.FailureRows
