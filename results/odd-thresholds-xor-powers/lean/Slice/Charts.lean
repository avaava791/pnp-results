import Slice.Layers
import Slice.TagScore
import Slice.SeedGuard

/-!
Local certificates for the score and its equality cases. Endpoint
tables may be defined on larger domains than the final q-bit atoms.
The extra p coordinates of the padded construction can mix with all
other coordinates of the tested flat.
-/
namespace Slice.Charts
open Slice.Block Slice.Layers Slice.SeedGuard Slice.TagScore
open Slice.MachineColour Slice.Transfer

variable {α : Type} {m n D d q p h : Nat}
variable {step : α → α} {a g : α} {A : Tables α q}

/-- Only ordinary full-dimensional translates need a whole-table label. -/
def Whole (A : Tables α q) (f : Word (6*q) → Bool) :=
  ∀ x, A.ok (6*q) (fun y => f (xorWord x y)) ∧
    A.label (6*q) (fun y => f (xorWord x y)) = none

/-- Test the endpoint table only on q-bit charts of its exact image.
    This condition is vacuous at every other image dimension. -/
def Endpoint (A : Tables α q) (v : V α) (b : Piece m) :=
  ∀ u : Word q → Word b.d, Lin u → (∀ x, u x = zero b.d → x = zero q) →
    (∀ y, reach b [] y ↔ ∃ x, y = u x) →
    A.ok q (fun x => b.f (u x)) ∧ A.label q (fun x => b.f (u x)) = some v

/-- Factor the given endpoint projection through its actual image,
    keeping both the output and the label. -/
theorem endpoint_atom {b : Piece m} {v : V α} (test : Endpoint A v b)
    (rank : endpoint b = q) :
    ∃ c : Piece m, Atom A c ∧ name A.label c = some v ∧ ∀ x, c.f (c.h x) = b.f (b.h x) := by
  obtain ⟨r,u,z,hu,inj,hz,onto,fac⟩ := coordinates b.lin
  have eq : reach b [] = project (all r) u := by
    funext t
    apply propext
    constructor
    · rintro ⟨y,_,rfl⟩
      exact ⟨z y,trivial,fac y⟩
    · rintro ⟨x,_,rfl⟩
      obtain ⟨y,rfl⟩ := onto x
      exact ⟨y,fun _ h => (List.not_mem_nil h).elim,(fac y).symm⟩
  unfold endpoint at rank
  rw [eq,image_dim hu inj (all_sub r),all_dim] at rank
  subst r
  obtain ⟨ok,label⟩ := test u hu inj (fun y => by
    simp only [eq,project,all,true_and])
  let c : Piece m := ⟨q,1,z,fun x => b.f (u x),hz⟩
  have nm : name A.label c = some v := label
  refine ⟨c,⟨ok,?_,?_,onto⟩,nm,?_⟩
  · rw [nm]; rfl
  · change q = 1*q
    omega
  · intro x
    exact congrArg b.f (fac x).symm

theorem saturated_shape {b c : Piece m} {e : V α × V α}
    (legal : Legal step a g e) (left : Endpoint A e.1 b) (right : Endpoint A e.2 c)
    (sat : Saturated (2*q) q b c) : Shape step a g A 0 (board [b,c]) := by
  obtain ⟨s,hs,ns,es⟩ := endpoint_atom left sat.rank_left
  obtain ⟨t,ht,nt,et⟩ := endpoint_atom right sat.rank_right
  refine ⟨some e,[s,t],?_,?_,?_,?_,?_⟩
  · simpa using legal
  · simp [edgeNames,ns,nt]
  · simp [hs,ht]
  · funext x
    simp only [board,es,et]
  · have hm := sat.flat_dim
    simp
    omega

theorem whole_shape {f : Word (6*q) → Bool} (whole : Whole A f)
    (x : Word (6*q)) {u : Word m → Word (6*q)} (hu : Lin u)
    (inj : ∀ t, u t = zero (6*q) → t = zero m) (size : m = 6*q) :
    Shape step a g A 0 (Restriction f x u) := by
  let b : Piece m := ⟨6*q,6,u,fun y => f (xorWord x y),hu⟩
  have nm : name A.label b = none := (whole x).2
  have good : Atom A b := by
    refine ⟨(whole x).1,by rw [nm]; rfl,rfl,?_⟩
    intro t
    have eq : dimS (project (all m) u) = dimS (all (6*q)) := by
      rw [image_dim hu inj (all_sub m),all_dim,all_dim,size]
    obtain ⟨y,_,hy⟩ := same_space (project_sub (all_sub m) hu) (all_sub _)
      (fun _ _ => trivial) eq t trivial
    exact ⟨y,hy.symm⟩
  exact ⟨none,[b],by simp,by simp [edgeNames,nm],by simp [good],
    by funext y; simp [board,b,Restriction],by simp [size]⟩

/-- A split by a tag may need a nonzero affine offset before the
    smaller of the two tag fibers can be used. -/
theorem score_shift (F : Word m → Bool) (t : Word m) :
    TagScore.score (fun y => F (xorWord t y)) = TagScore.score F := by
  have eq : fixedDiff (fun y => F (xorWord t y)) = fixedDiff F := by
    funext u
    apply propext
    constructor
    · intro hf x
      have h₁ := hf (xorWord t x)
      have h₂ := hf (xorWord t (zero m))
      simpa only [deriv,← assoc,selfAdd,zeroAdd] using h₁.trans h₂.symm
    · intro hf x
      simpa only [deriv,assoc] using (hf (xorWord t x)).trans (hf (xorWord t (zero m))).symm
  unfold TagScore.score
  rw [eq]

/-- The three geometric tests. The second test supplies labels on the
    two original projections only when their joint image has full dimension.
    The split test uses only one of the two fibers. -/
inductive Tests (step : α → α) (a g : α) (A : Tables α q) (h : Nat)
    (F : Word m → Bool) : Prop
  | outside (test : 3*q ≤ m → ∀ u, fixedDiff F u → u = zero m)
  | single (b c : Piece m) (eq : F = board [b,c]) (edge : Edge h (2*q) q b c)
      (labels : TagScore.joint b c = 2*q → ∃ e : V α × V α, Legal step a g e ∧
        Endpoint A e.1 b ∧ Endpoint A e.2 c)
  | double (t : Word m) (n k : Nat) (z : Word n → Word m) (hz : Lin z)
      (size : m = n+1) (b c : Piece n)
      (slice : (fun y => F (xorWord t (z y))) = board [b,c])
      (cap : k+2 ≤ 2*q) (edge : Edge h k q b c)

theorem tests_local {F : Word m → Bool} (hm : m ≤ 6*q)
    (tests : Tests step a g A h F) :
    ∃ G : Word m → Bool, TagScore.score G = TagScore.score F ∧ TagScore.Local h q G := by
  cases tests with
  | outside test => exact ⟨F,rfl,.outside hm test⟩
  | single b c eq edge => exact ⟨F,rfl,.single b c eq edge⟩
  | double t n k z hz size b c slice cap edge =>
    exact ⟨_,score_shift F t,.double n k z hz size b c slice cap edge⟩

/-- Local hypotheses only at dimension at least 3q. In particular this
    predicate does not mention the score, a basis of the image, a list
    of atoms, or joint certificates. -/
def Core (step : α → α) (a g : α) (A : Tables α q) (h : Nat)
    (f : Word (6*q) → Bool) :=
  ∀ m (x : Word (6*q)) (u : Word m → Word (6*q)), Lin u →
    (∀ t, u t = zero (6*q) → t = zero m) → 3*q ≤ m →
    Tests step a g A h (Restriction f x u)

theorem single_core {f : Word (6*q) → Bool} (hh : 2 ≤ h) (hq : 2*h ≤ q)
    (whole : Whole A f) (core : Core step a g A h f) : Single step a g A 0 f := by
  intro m x u hu hi
  have hm := injective_bound (all_sub m) hu (fun x _ => hi x)
  rw [all_dim] at hm
  have cases' : Tests step a g A h (Restriction f x u) := by
    by_cases large : 3*q ≤ m
    · exact core m x u hu hi large
    · exact .outside (fun h => (large h).elim)
  obtain ⟨G,eq,ht⟩ := tests_local hm cases'
  have upper := (TagScore.classify G hh hq ht).1
  rw [show 2*(3*q+0) = 6*q by omega]
  refine ⟨by omega,?_⟩
  intro hit
  cases cases' with
  | outside test =>
    exact whole_shape whole x hu hi (((exterior _ hm test).2 hit).1)
  | single b c form edge labels =>
    rw [form] at hit ⊢
    have sat := (one_tag b c hh hq edge).2 (by omega)
    obtain ⟨e,legal,left,right⟩ := labels (by
      unfold TagScore.joint
      have dim := sat.flat_dim
      have ker := sat.kernel_max
      omega)
    exact saturated_shape legal left right sat
  | double t n k z hz size b c slice cap edge =>
    have lt := two_tags (fun y => Restriction f x u (xorWord t y))
      z hz size b c slice hh hq cap edge
    rw [score_shift] at lt
    omega

/-- On a surjective change of parameters each additional coordinate
    contributes exactly two units of score. -/
theorem score_pull (F : Word n → Bool) {z : Word m → Word n} (hz : Lin z)
    (onto : ∀ y, ∃ x, z x = y) :
    TagScore.score (fun x => F (z x)) + 2*n = TagScore.score F + 2*m := by
  have eq : fixedDiff (fun x => F (z x)) = fun u => fixedDiff F (z u) := by
    funext u
    apply propext
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := onto y
      simpa only [deriv,hz.z,hz.add] using h x
    · intro h x
      simpa only [deriv,hz.z,hz.add] using h (z x)
  have full : grow (fixedDiff F) z = all n := by
    funext y
    obtain ⟨x,rfl⟩ := onto y
    exact propext ⟨fun _ => trivial,fun _ => ⟨x,by rw [selfAdd]; exact (fixed_sub F).z⟩⟩
  have c := grow_count (fixed_sub F) hz
  rw [full,(dimS_spec (all_sub n)).2,all_dim,(dimS_spec (sub_pre (fixed_sub F) hz)).2,
    (dimS_spec (fixed_sub F)).2,← Nat.pow_add,← Nat.pow_add] at c
  have dim := congrArg Nat.log2 c
  simp only [Nat.log2_two_pow] at dim
  unfold TagScore.score
  rw [eq]
  omega

theorem shape_pull {r : Nat} {F : Word n → Bool} (s : Shape step a g A p F)
    {z : Word m → Word n} (hz : Lin z) (onto : ∀ y, ∃ x, z x = y) (size : m = n+r) :
    Shape step a g A (p+r) (fun x => F (z x)) := by
  obtain ⟨e,bs,legal,names,ok,rfl,lim⟩ := s
  refine ⟨e,bs.map (pull hz),legal,(pull_names hz bs A).trans names,?_,?_,by omega⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    apply atom_pull (ok c hc) hz
    intro y
    obtain ⟨v,rfl⟩ := (ok c hc).2.2.2 y
    obtain ⟨u,rfl⟩ := onto v
    exact ⟨u,rfl⟩
  · exact funext (fun x => (pull_board hz bs x).symm)

/-- Restricting a global map to an injective local parametrization
    cannot increase its nullity. -/
theorem loss {r : Nat} {L : Word D → Word d} (hl : Lin L)
    (cap : dimS (trim (all D) L) ≤ r) {u : Word m → Word D} (hu : Lin u)
    (inj : ∀ x, u x = zero D → x = zero m) {v : Word n → Word d}
    (hv : Lin v) {z : Word m → Word n} (hz : Lin z)
    (fac : ∀ x, L (u x) = v (z x)) : m ≤ n + r := by
  have lt := trim_sub (all_sub m) hz
  have b := dim_subset (project_sub lt hu) (trim_sub (all_sub D) hl) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨trivial,by rw [fac,hx.2,hv.z]⟩)
  rw [image_dim hu inj lt] at b
  have h := rank_bound (all_sub m) hz
  rw [all_dim] at h
  omega

/-- Pull back an arbitrary single-copy certificate along a linear map
    whose kernel has dimension at most r. Equality forces the full loss
    r on the very restriction being tested. -/
theorem single_extend {r : Nat} {f : Word d → Bool} (s : Single step a g A p f)
    {L : Word D → Word d} (hl : Lin L) (cap : dimS (trim (all D) L) ≤ r) :
    Single step a g A (p+r) (fun x => f (L x)) := by
  intro m x u hu hi
  obtain ⟨n,v,z,hv,iv,hz,onto,fac⟩ := coordinates (Realize.compose hu hl)
  have bound := loss hl cap hu hi hv hz fac
  have eq : Restriction (fun y => f (L y)) x u =
      fun t => Restriction f (L x) v (z t) := by
    funext t
    simp only [Restriction,hl.add,fac]
  rw [eq]
  obtain ⟨upper,tight⟩ := s n (L x) v hv iv
  have hscore := score_pull (Restriction f (L x) v) hz onto
  refine ⟨by omega,?_⟩
  intro hit
  exact shape_pull (tight (by omega)) hz onto (by omega)

/-- Omit p leading coordinates. No alignment of the tested flat
    with the omitted coordinates is necessary. -/
theorem single_padded {f : Word (6*q) → Bool} (hh : 2 ≤ h) (hq : 2*h ≤ q)
    (whole : Whole A f) (core : Core step a g A h f) (p : Nat) :
    Single step a g A p (fun x : Word (6*q+p) => f (back p x)) := by
  have cap : dimS (trim (all (6*q+p)) (back (d:=6*q) p)) ≤ p :=
    injective_bound (trim_sub (all_sub _) (Realize.back_lin (6*q) p))
      (Realize.front_lin (6*q) p) (fun x hx hf => Realize.joint_zero x hf hx.2)
  simpa only [Nat.zero_add] using
    single_extend (single_core hh hq whole core) (Realize.back_lin (6*q) p) cap

/-- Padding contributes p independent private coordinates to every
    edge witness, including those with no private coordinates initially. -/
theorem atlas_padded {r : Nat} {f : Word d → Bool} {H : V α → Word q → Bool}
    (atlas : Realize.EdgeAtlas step a g f H r) (p : Nat) :
    Realize.EdgeAtlas step a g (fun x : Word (d+p) => f (back p x)) H (r+p) := by
  have addition {k : Nat} (i j : Word k) (x y : Word d) :
      join (xorWord i j) (xorWord x y) = xorWord (join i x) (join j y) := by
    induction i with
    | nil => cases j; rfl
    | cons _ _ ih => cases j; simp [join,xorWord,ih]
  have tail {k : Nat} (i : Word k) (x : Word d) : back k (join i x) = x := by
    induction i with
    | nil => rfl
    | cons _ _ ih => exact ih
  intro e legal
  obtain ⟨C⟩ := atlas e legal
  refine ⟨⟨join (zero p) C.anchor,
    fun u v w => join (front r p w) (C.emb u v (back p w)),?_,?_,?_,?_⟩⟩
  · rw [(Realize.front_lin r p).z,(Realize.back_lin r p).z,C.z]
    exact (join_zero _ _).mpr ⟨rfl,rfl⟩
  · intro u v w x y z
    rw [(Realize.front_lin r p).add,(Realize.back_lin r p).add,C.add,addition]
  · intro u v w eq
    obtain ⟨head,proj⟩ := (join_zero _ _).mp eq
    obtain ⟨hu,hv,hw⟩ := C.inj u v _ proj
    exact ⟨hu,hv,Realize.joint_zero w head hw⟩
  · intro u v w
    rw [(Realize.back_lin d p).add,tail,tail,C.value]

end Slice.Charts
