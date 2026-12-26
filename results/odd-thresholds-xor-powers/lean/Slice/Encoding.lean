import Slice.Bounds

/-! A full selector fibre for every seed, from additive binary coordinates.
No assumption of a good slice or decoding after restriction is needed. -/
namespace Slice.Encoding
open Slice.Block Slice.SeedGuard Slice.Selector Slice.Challenge Slice.ResidualParity
open Slice.Layers Slice.MachineColour
open Lean.Grind

variable {K : Type} [Field K] [IsCharP K 2] {w p k d : Nat} {C : Header K w p k}

structure Code (C : Header K w p k) where
  enc : K → Word p
  inj : ∀ a b, enc a = enc b → a = b
  zeroed : enc 0 = zero p
  plus : ∀ a b, enc (a+b) = xorWord (enc a) (enc b)
  additive : ∀ E ∈ [C.seed,C.cube,C.payload,C.slope], ∀ u v,
    E (C.head (xorWord u v)) = E (C.head u) + E (C.head v)

variable (E : Code C) (s : K)

omit [IsCharP K 2] in
theorem decodes (code : Code C) : Raw.Decodes C := by
  intro f hf x y z
  rw [code.additive f hf,code.additive f hf]

def rows (y : Word w) : Word (p+p+p) :=
  join (E.enc (C.seed (C.head y))) (join (E.enc (C.cube (C.head y)))
    (E.enc (C.slope (C.head y) + s*C.payload (C.head y))))

omit [IsCharP K 2] in
theorem operator_lin (F : Word w → K) (add : ∀ u v, F (xorWord u v) = F u + F v) :
    Lin (fun y => E.enc (F y)) := by
  have eq (x y) : E.enc (F (xorWord x y)) = xorWord (E.enc (F x)) (E.enc (F y)) := by
    rw [add,E.plus]
  exact ⟨by simpa only [selfAdd] using eq (zero w) (zero w),eq⟩

omit [IsCharP K 2] in
theorem rows_lin : Lin (rows E s) := by
  apply join_lin
  · exact operator_lin E _ (E.additive _ (by simp))
  apply join_lin
  · exact operator_lin E _ (E.additive _ (by simp))
  apply operator_lin
  intro x y
  rw [E.additive C.slope (by simp),E.additive C.payload (by simp)]
  grind

theorem row_zero (x : Word w) :
    rows E s x = zero (p+p+p) →
    C.seed (C.head x) = 0 ∧ C.cube (C.head x) = 0 ∧
      C.slope (C.head x) = s*C.payload (C.head x) := by
  intro h
  obtain ⟨a,b⟩ := (join_zero _ _).mp h
  obtain ⟨c,z⟩ := (join_zero _ _).mp b
  have eq := E.inj _ _ (z.trans E.zeroed.symm)
  exact ⟨E.inj _ _ (a.trans E.zeroed.symm),E.inj _ _ (c.trans E.zeroed.symm),by grind⟩

theorem rest_mono {P Q : Word d → Prop} (h : ∀ x, P x → Q x) (ts : List (Token d k)) :
    ∀ x, rest ts P x → rest ts Q x := by
  induction ts generalizing P Q with
  | nil => exact h
  | cons a as ih =>
    exact ih (P:=step a P) (Q:=step a Q) (fun x hx => ⟨⟨h x hx.1.1,hx.1.2⟩,hx.2⟩)

theorem full (hw : w = 4*p+C.challenges.length*(2*k)) :
    dimS (trim (all w) (rows E s)) = w-3*p ∧
    ∀ t, ∃ x, rows E s x = t := by
  let T := trim (all w) (rows E s)
  have sub : Block.Sub T := trim_sub (all_sub w) (rows_lin E s)
  let P := trim T C.third
  have hp : Block.Sub P := trim_sub sub C.thirdLin
  have inc : ∀ x, P x → trim (all w) C.head x := by
    intro x hx
    obtain ⟨a,b,c⟩ := row_zero E s x hx.1.2
    obtain ⟨a',b',c'⟩ := row_zero E s (zero w) (rows_lin E s).z
    have eq := C.thirdWord _ _ (hx.2.trans C.thirdLin.z.symm)
    exact ⟨trivial,(C.decode _ _ (a.trans a'.symm) (b.trans b'.symm) eq
      (by rw [c,c',eq])).trans C.linear.z⟩
  have z : dimS (rest C.challenges P) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨x,hx,hne⟩ := dim_positive (rest_sub C.challenges hp) pos
    exact hne (C.faithful _ (rest_mono inc C.challenges x hx))
  have a := rest_loss C.challenges hp
  have b := rank_bound sub C.thirdLin
  have c := rank_nullity (all_sub w) (rows_lin E s)
  rw [all_dim] at c
  have ps := project_sub (all_sub w) (rows_lin E s)
  have ds := (dimS_spec ps).1
  change dimS P ≤ _ at a
  change dimS T ≤ dimS P + _ at b
  change dimS T + _ = _ at c
  have eq : dimS (project (all w) (rows E s)) = dimS (all (p+p+p)) := by
    rw [all_dim]; omega
  refine ⟨show dimS T = w-3*p by omega,fun t => ?_⟩
  obtain ⟨x,_,h⟩ := TagScore.same_space ps (all_sub _) (fun _ _ => trivial) eq t trivial
  exact ⟨x,h.symm⟩

theorem unpack {u u' : Word d} {v v' : Word p} (e : join v u = join v' u') :
    v = v' ∧ u = u' := by
  constructor
  · simpa only [front_join] using congrArg (front d p) e
  · simpa only [back_join] using congrArg (back p (d:=d)) e

include E in
theorem slice (hw : w = 4*p+C.challenges.length*(2*k)) :
    ∃ (a : Word w) (v : Word (w-3*p) → Word w), Lin v ∧
      (∀ x, v x = zero w → x = zero _) ∧ Raw.SliceAt C s a v := by
  obtain ⟨size,onto⟩ := full E s hw
  obtain ⟨n,v,hv,dim,inj,span⟩ := Section.basis (trim_sub (all_sub w) (rows_lin E s))
  rw [size] at dim
  subst n
  obtain ⟨a,ha⟩ := onto (join (E.enc s) (join (E.enc (s^3)) (E.enc 0)))
  refine ⟨a,v,hv,inj,?_⟩
  intro y
  have z := ((span _).mpr ⟨y,rfl⟩).2
  have eq : rows E s (xorWord a (v y)) =
      join (E.enc s) (join (E.enc (s^3)) (E.enc 0)) := by
    rw [(rows_lin E s).add,z,add0,ha]
  obtain ⟨hs,t⟩ := unpack eq
  obtain ⟨hc,hp⟩ := unpack t
  have e := E.inj _ _ hp
  exact ⟨E.inj _ _ hs,E.inj _ _ hc,by grind⟩

variable {α : Type} {q r h n : Nat} {step : α → α} {a g : α} {A : Tables α q}
  (verify : K → List Bool → Prop) (bits : K → Word (6*q) → Bool)

/-- Data on the inner family and elementary selector size conditions.
No condition on the output function or on its affine restrictions. -/
structure Family (C : Header K w p k) (step : α → α) (a g : α) (A : Tables α q)
    (r h : Nat) : Prop where
  width : w = 4*p+C.challenges.length*(2*k)
  guard : 6*p+6*q < 2*r
  pad : 6*q+2 < 2*p
  enough : 3*p+6*q < k
  hh : 2 ≤ h
  hq : 2*h ≤ q
  big : 4 < q
  tests : ∀ s, Selected.Good C.challenges.length verify s →
    Charts.Whole A (bits s) ∧ Charts.Core step a g A h (bits s)
  success : ∃ (s : K) (H : V α → Word q → Bool),
    Selected.Good C.challenges.length verify s ∧
    Realize.EdgeAtlas step a g (bits s) H (2*q)

variable (family : Family verify bits C step a g A r h)
include family E

theorem inputs : Raw.Inputs C verify bits step a g A r h := by
  refine ⟨decodes E,family.width,family.guard,family.pad,family.enough,
    family.hh,family.hq,family.big,family.tests,?_⟩
  obtain ⟨s,H,good,edge⟩ := family.success
  obtain ⟨z,v,lin,inj,valid⟩ := slice E s family.width
  exact ⟨s,H,z,v,good,edge,lin,inj,valid⟩

theorem transfer (fixed : Bool) :
    Transfer.Interface step a g
      (Sharp.Equality (Raw.output C verify bits (Raw.layout w q r)) fixed) :=
  Raw.interface C verify bits (inputs E verify bits family) fixed

theorem threshold (fixed : Bool) (fix : step g = g)
    (hit : TraceLength.First step a g n) :
    CounterFamily.First (Raw.output C verify bits (Raw.layout w q r)) fixed (2 * max n 1 + 1) :=
  Raw.threshold C verify bits (inputs E verify bits family) fixed fix hit

theorem finite_iff (fixed : Bool) (fix : step g = g) :
    (∃ j, j%2=1 ∧ Sharp.Equality (Raw.output C verify bits (Raw.layout w q r)) fixed j)
      ↔ Hits step g a :=
  Raw.finite_iff C verify bits (inputs E verify bits family) fixed fix

theorem recover {t N L num den : Nat} {fixed : Bool} (fix : step g = g)
    (hit : TraceLength.First step a g N) (slack : n+2 ≤ t)
    (gap : N ≤ 2^t ∨ 2^(t*t) ≤ N)
    (first : CounterFamily.First (Raw.output C verify bits (Raw.layout w q r)) fixed L)
    (est : Gap.Estimates n L num den) :
    num < 2^(2*t)*den ↔ N ≤ 2^t :=
  Gap.recover fix (transfer E verify bits family fixed) hit slack gap
    first.1 first.2.1 first.2.2 est

end Slice.Encoding
