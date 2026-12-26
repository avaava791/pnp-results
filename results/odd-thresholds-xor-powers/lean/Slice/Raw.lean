import Slice.Selected
import Slice.ResidualParity

/-!
A single global selector, evaluated once on the actual input.
Projection to an arbitrary tested subspace automatically supplies
Selected.Observed. Field coordinates are abstract binary linear encodings.
-/
namespace Slice.Raw
open Slice.Block Slice.Layers Slice.SeedGuard Slice.Realize Slice.Selector
open Slice.MachineColour Slice.Challenge Slice.ResidualParity
open Lean.Grind

variable {K α : Type} {n m d p w k q r D h : Nat}

def token (z : Word w) {u : Word n → Word w} (hu : Lin u) (c : Token w k) :
    Token n k :=
  ⟨fun y => c.left (u y),fun y => c.right (u y),
   xorWord c.x (c.left z),xorWord c.y (c.right z),compose hu c.linL,compose hu c.linR⟩

theorem token_value (z : Word w) {u : Word n → Word w} (hu : Lin u)
    (c : Token w k) (x : Word n) :
    value (token z hu c) x = value c (xorWord z (u x)) := by
  simp only [value,token,c.linL.add,c.linR.add,assoc]

theorem remap (z : Word w) {u : Word n → Word w} (hu : Lin u) (cs : List (Token w k))
    (P : Word n → Prop) (Q : Word w → Prop) (hp : ∀ x, P x → Q (u x))
    (x : Word n) (hx : rest (cs.map (token z hu)) P x) : rest cs Q (u x) := by
  induction cs generalizing P Q with
  | nil => exact hp x hx
  | cons c cs ih =>
    exact ih _ _ (fun y h => ⟨⟨hp y h.1.1,h.1.2⟩,h.2⟩) hx

theorem cancel_left (z x y : Word w) (h : xorWord z x = xorWord z y) : x = y := by
  simpa only [← assoc,selfAdd,zeroAdd] using congrArg (xorWord z) h

def induced (C : Header K w p k) (z : Word w) {u : Word n → Word w} (hu : Lin u)
    (inj : ∀ x, u x = zero w → x = zero n) : Header K n p k where
  head y := C.head (u y)
  linear := compose hu C.linear
  challenges := C.challenges.map (token z hu)
  faithful := fun x hx => inj x (C.faithful _ (remap z hu C.challenges _ _
      (fun _ ht => ⟨trivial,ht.2⟩) x hx))
  seed y := C.seed (xorWord (C.head z) y)
  cube y := C.cube (xorWord (C.head z) y)
  payload y := C.payload (xorWord (C.head z) y)
  slope y := C.slope (xorWord (C.head z) y)
  decode := fun _ _ h₁ h₂ h₃ h₄ => cancel_left _ _ _ (C.decode _ _ h₁ h₂ h₃ h₄)
  third y := C.third (u y)
  thirdLin := compose hu C.thirdLin
  thirdWord := by
    intro a b he
    rw [← C.linear.add,← C.linear.add]
    apply C.thirdWord
    rw [C.thirdLin.add,C.thirdLin.add,he]

variable [Field K] [IsCharP K 2] (C : Header K w p k) (check : K → List Bool → Prop)
  (bits : K → Word (6*q) → Bool)

/-- Affineness of four field decoders on the selector word. -/
def Decodes :=
  ∀ E ∈ [C.seed,C.cube,C.payload,C.slope], ∀ a b c,
    E (C.head (xorWord (xorWord a b) c)) =
    E (C.head a) + E (C.head b) + E (C.head c)

def Accept (y : Word w) :=
  C.cube (C.head y) = C.seed (C.head y)^3 ∧
  C.slope (C.head y) = C.seed (C.head y)*C.payload (C.head y) ∧
  check (C.seed (C.head y)) (C.challenges.map (fun c => value c y))

omit [IsCharP K 2] in
theorem closed (dec : Decodes C) (z : Word w) {u : Word n → Word w} (hu : Lin u)
    (inj : ∀ x, u x = zero w → x = zero n) :
    ternaryFlat (records (induced C z hu inj)) := by
  rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨a,rfl,rfl,rfl,rfl⟩ ⟨b,rfl,rfl,rfl,rfl⟩ ⟨c,rfl,rfl,rfl,rfl⟩
  have E (e) (he : e ∈ [C.seed,C.cube,C.payload,C.slope]) :
      e (xorWord (C.head z) (C.head (u a))) + e (xorWord (C.head z) (C.head (u b))) +
      e (xorWord (C.head z) (C.head (u c))) =
      e (xorWord (C.head z) (C.head (u (xorWord (xorWord a b) c)))) := by
    simp only [← C.linear.add,← dec e he,shuffle z (u a) z (u b),selfAdd,zeroAdd,
      hu.add]
    rw [comm (xorWord (u a) (u b)),assoc,comm (u c)]
  exact ⟨xorWord (xorWord a b) c,E C.seed (by simp),E C.cube (by simp),
    E C.payload (by simp),E C.slope (by simp)⟩

omit [IsCharP K 2] in
theorem valid (dec : Decodes C) (z : Word w) {u : Word n → Word w} (hu : Lin u)
    (inj : ∀ x, u x = zero w → x = zero n)
    (allok : ∀ y, Accept C check (xorWord z (u y))) :
    Valid (induced C z hu inj) check := by
  refine ⟨closed C dec z hu inj,?_,?_⟩
  · rintro _ _ _ _ ⟨y,rfl,rfl,rfl,rfl⟩
    simpa only [induced,C.linear.add] using And.intro (allok y).1 (allok y).2.1
  · intro y
    simpa only [induced,List.map_map,Function.comp_def,token_value,C.linear.add]
      using (allok y).2.2

open scoped Classical

/-- Evaluate the selector and the invalid-case inner product on one
input. No maximization or search over witnesses is in this expression. -/
noncomputable def output (I : Flat D w (6*q) r) (x : Word D) : Bool :=
  if Accept C check (I.W x) then bits (C.seed (C.head (I.W x))) (I.X x)
  else dot (I.U x) (I.V x)

def restrict (I : Flat D w d r) {u : Word m → Word D} (lin : Lin u)
    (inj : ∀ y, u y = zero D → y = zero m) : Flat m w d r :=
  ⟨fun y => I.W (u y),fun y => I.X (u y),fun y => I.U (u y),fun y => I.V (u y),
   compose lin I.Wlin,compose lin I.Xlin,compose lin I.Ulin,compose lin I.Vlin,
   fun x A B E H => inj x (I.faithful _ A B E H)⟩

omit [IsCharP K 2] in
theorem observed (dec : Decodes C) (hw : w = 4*p+C.challenges.length*(2*k)) (I : Flat D w (6*q) r)
    (x : Word D) {u : Word m → Word D} (lin : Lin u)
    (inj : ∀ y, u y = zero D → y = zero m) :
    Selected.Observed p k (restrict I lin inj) (Restriction (output C check bits I) x u)
      check bits := by
  let B := restrict I lin inj
  by_cases ok : ∀ t, Accept C check (I.W (xorWord x (u t)))
  · right
    obtain ⟨n,v,z,hv,iv,hz,onto,fac⟩ := coordinates B.Wlin
    have rank : n = wRank B := by
      have rwimg : project (all m) B.W = project (all n) v := by
        funext y
        apply propext
        constructor
        · rintro ⟨t,_,rfl⟩
          exact ⟨z t,trivial,fac t⟩
        · rintro ⟨t,_,rfl⟩
          obtain ⟨s,rfl⟩ := onto t
          exact ⟨s,trivial,(fac s).symm⟩
      rw [wRank,rwimg,image_dim hv iv (all_sub n),all_dim]
    have ev (t) : I.W (xorWord x (u t)) = xorWord (I.W x) (v (z t)) := by
      rw [I.Wlin.add]
      exact congrArg (xorWord (I.W x)) (fac t)
    have allok : ∀ t, Accept C check (xorWord (I.W x) (v t)) := by
      intro t
      obtain ⟨s,rfl⟩ := onto t
      rw [← ev]
      exact ok s
    refine ⟨n,induced C (I.W x) hv iv,rank,?_,valid C check dec _ hv iv allok,?_⟩
    · simp only [induced,List.length_map]
      exact hw
    · intro same
      refine ⟨I.X x,?_⟩
      funext t
      have eq := same (z t)
      simp only [induced] at eq
      simp only [Restriction,output,allok (z t),↓reduceIte,ev,C.linear.add,eq,I.Xlin.add]
      rfl
  · left
    obtain ⟨a,bad⟩ := Classical.not_forall.mp ok
    let t := xorWord x (u a)
    refine ⟨a,I.U t,I.V t,?_⟩
    intro y hy
    have hy' : I.W (u y) = zero w := hy
    have fail : ¬Accept C check (I.W (xorWord t (u y))) := by
      rw [I.Wlin.add,hy',add0]
      exact bad
    unfold Restriction
    rw [lin.add,← assoc]
    change output C check bits I (xorWord t (u y)) = _
    rw [output,ite_eq_right fail,I.Ulin.add,I.Vlin.add]
    rfl

/-- Global bit order is both inner-product halves, the selector, then X. -/
def layout (w q r : Nat) : Flat (6*q+(w+2*r)) w (6*q) r := by
  let pre := front (6*q) (w+2*r)
  let f := front_lin (6*q) (w+2*r)
  let both := fun y => front w (2*r) (pre y)
  have fb : Lin both := compose f (front_lin w (2*r))
  let two : Word (2*r) → Word (r+r) := fun x => (Nat.two_mul r) ▸ x
  have lf : Lin two := by
    have eid {s t : Nat} (e : s = t) : Lin (fun x : Word s => (e ▸ x : Word t)) := by
      subst t
      exact ⟨rfl,fun _ _ => rfl⟩
    exact eid (Nat.two_mul r)
  have it : ∀ x, two x = zero (r+r) → x = zero (2*r) := by
    have eid {s t : Nat} (e : s = t) (x : Word s) :
        (e ▸ x : Word t) = zero t → x = zero s := by
      subst t
      exact id
    exact eid (Nat.two_mul r)
  have halves := compose fb lf
  exact ⟨fun y => back (2*r) (pre y), back (w+2*r),
    fun y => front r r (two (both y)), fun y => back r (two (both y)),
    compose f (back_lin w (2*r)),back_lin (6*q) (w+2*r),
    compose halves (front_lin r r),compose halves (back_lin r r),
    fun y sw sx su sv => joint_zero y
      (joint_zero (pre y) (it _ (joint_zero _ su sv)) sw) sx⟩

def expand {i : Nat} (v : Word i → Word w)
    (y : Word (d+(i+2*r))) : Word (d+(w+2*r)) :=
  let t := front d (i+2*r) y
  join (join (front i (2*r) t) (v (back (2*r) t))) (back (i+2*r) y)

theorem expand_lin {i : Nat} {v : Word i → Word w} (hv : Lin v) :
    Lin (expand (d:=d) (r:=r) v) :=
  join_lin (join_lin (compose (front_lin d (i+2*r)) (front_lin i (2*r)))
    (compose (compose (front_lin d (i+2*r)) (back_lin i (2*r))) hv)) (back_lin d (i+2*r))

theorem expand_inj {i : Nat} {v : Word i → Word w} (iv : ∀ y, v y = zero w → y = zero i)
    (y : Word (d+(i+2*r))) (eq : expand v y = zero (d+(w+2*r))) :
    y = zero (d+(i+2*r)) := by
  obtain ⟨h₁,h₂⟩ := (join_zero _ _).mp eq
  obtain ⟨h₃,h₄⟩ := (join_zero _ _).mp h₁
  exact joint_zero _ (joint_zero _ h₃ (iv _ h₄)) h₂

/-- Existence of a selector subspace with the field equations for one seed.
Challenge values on it need not be assumed valid. -/
def SliceAt (s : K) (z : Word w) (v : Word (w-3*p) → Word w) :=
  ∀ a, let y := C.head (xorWord z (v a))
       C.seed y = s ∧ C.cube y = s^3 ∧ C.slope y = s * C.payload y

omit [IsCharP K 2] in
theorem embed_value {s : K} {z : Word w} {v : Word (w-3*p) → Word w}
    (good : Selected.Good C.challenges.length check s)
    (slice : SliceAt C s z v) (y : Word (6*q+(w-3*p+2*r))) :
    output C check bits (layout w q r)
      (xorWord (join (join (zero (2*r)) z) (zero (6*q))) (expand v y)) =
    bits s (back (w-3*p+2*r) y) := by
  let coord := back (2*r) (front (6*q) (w-3*p+2*r) y)
  let a := join (join (zero (2*r)) z) (zero (6*q))
  let L := layout w q r
  have header : L.W (xorWord a (expand v y)) = xorWord z (v coord) := by
    rw [L.Wlin.add]
    simp only [L,layout,a,expand,front_join,back_join,coord]
  have argument : L.X (xorWord a (expand v y)) = back (w-3*p+2*r) y := by
    rw [L.Xlin.add]
    simp only [L,layout,a,expand,back_join,zeroAdd]
  obtain ⟨hs,hc,hv⟩ := slice coord
  have ok : Accept C check (xorWord z (v coord)) := by
    unfold Accept
    rw [hs]
    exact ⟨hc,hv,good _ (List.length_map ..)⟩
  change output C check bits L (xorWord a (expand v y)) = _
  rw [output,header,ite_eq_left ok,hs,argument]

variable {step : α → α} {a g : α} {A : Tables α q}

/-- Assumptions on the field encodings and successful inner tables.
These do not concern any restriction of the outer function. -/
structure Inputs (step : α → α) (a g : α) (A : Tables α q)
    (r h : Nat) : Prop where
  dec : Decodes C
  width : w = 4*p+C.challenges.length*(2*k)
  guard : 6*p+6*q < 2*r
  pad : 6*q+2 < 2*p
  enough : 3*p+6*q < k
  hh : 2 ≤ h
  hq : 2*h ≤ q
  big : 4 < q
  tests : ∀ s, Selected.Good C.challenges.length check s → Charts.Whole A (bits s) ∧
    Charts.Core step a g A h (bits s)
  witness : ∃ (s : K) (H : V α → Word q → Bool) (z : Word w)
    (v : Word (w-3*p) → Word w), Selected.Good C.challenges.length check s ∧
    EdgeAtlas step a g (bits s) H (2*q) ∧ Lin v ∧
    (∀ x, v x = zero w → x = zero _) ∧ SliceAt C s z v

variable (inputs : Inputs C check bits step a g A r h)
include inputs

omit [IsCharP K 2] in
theorem observations : Selected.Data step a g A (output C check bits (layout w q r))
    check bits w p k C.challenges.length r h := by
  refine ⟨inputs.width,inputs.guard,inputs.pad,inputs.enough,inputs.hh,inputs.hq,
    inputs.big,?_,inputs.tests,?_⟩
  · intro m x u lin inj
    exact ⟨_,observed C check bits inputs.dec inputs.width _ x lin inj⟩
  obtain ⟨s,H,z,v,good,edge,lin,inj,hv⟩ := inputs.witness
  exact ⟨s,H,_,expand v,good,edge,expand_lin lin,expand_inj inj,embed_value C check bits good hv⟩

theorem interface (fixed : Bool) :
    Transfer.Interface step a g
      (Sharp.Equality (output C check bits (layout w q r)) fixed) :=
  Selected.transfer (observations C check bits inputs) fixed

theorem threshold (fixed : Bool) (fix : step g = g) (hit : TraceLength.First step a g n) :
    CounterFamily.First (output C check bits (layout w q r)) fixed (2 * max n 1 + 1) :=
  Selected.exact (observations C check bits inputs) fixed fix hit

theorem finite_iff (fixed : Bool) (fix : step g = g) :
    (∃ j, j%2=1 ∧ Sharp.Equality (output C check bits (layout w q r)) fixed j) ↔ Hits step g a :=
  Selected.finite_iff (observations C check bits inputs) fixed fix

end Slice.Raw
