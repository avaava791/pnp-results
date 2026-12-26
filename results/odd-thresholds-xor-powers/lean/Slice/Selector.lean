import Slice.Challenge
import Slice.Tags

/-!
A high-rank selector flat of valid points uses a single successful
seed. The proof uses ternary closure of the field-coordinate header,
the joint injectivity of header and challenge directions, and only
pointwise validity of the verifier on the given flat.
-/
namespace Slice.Selector
open Slice.Block Slice.SeedGuard Slice.Challenge
open Lean.Grind

variable {K : Type} [Field K] [IsCharP K 2]
variable {n p k d w m r h q : Nat}

/-- Coordinates on the affine W-projection. Affine offsets are absorbed
    into the four field decoders and the constants of the challenge pairs.
    The field encoding reflects equality, and the bits of the third word
    determine its decoded payload. -/
structure Header (K : Type) (n p k : Nat) where
  head : Word n → Word (4*p)
  linear : Lin head
  challenges : List (Token n k)
  faithful : ∀ u, rest challenges (trim (all n) head) u → u = zero n
  seed : Word (4*p) → K
  cube : Word (4*p) → K
  payload : Word (4*p) → K
  slope : Word (4*p) → K
  decode : ∀ a b, seed a = seed b → cube a = cube b →
    payload a = payload b → slope a = slope b → a = b
  third : Word n → Word p
  thirdLin : Lin third
  thirdWord : ∀ a b, third a = third b → payload (head a) = payload (head b)

variable (A : Header K n p k)

def records (s t u v : K) : Prop :=
  ∃ a, s = A.seed (A.head a) ∧ t = A.cube (A.head a) ∧
    u = A.payload (A.head a) ∧ v = A.slope (A.head a)

def constantSeed : Prop :=
  ∀ a, A.seed (A.head a) = A.seed (A.head (zero n))

/-- Nothing in pointwise validity quantifies over absent challenge values. -/
structure Valid (verify : K → List Bool → Prop) : Prop where
  closed : ternaryFlat (records A)
  tags : insideTags (records A) (fun x => x)
  accepted : ∀ z, verify (A.seed (A.head z))
    (A.challenges.map fun pair => value pair z)

omit [Field K] [IsCharP K 2] in
theorem typed (a : Word n) :
    records A (A.seed (A.head a)) (A.cube (A.head a))
      (A.payload (A.head a)) (A.slope (A.head a)) := ⟨a,rfl,rfl,rfl,rfl⟩

omit [Field K] [IsCharP K 2] in
theorem header_rank :
    n ≤ dimS (project (all n) A.head) + A.challenges.length * (2*k) := by
  have h := trim_sub (all_sub n) A.linear
  have r0 : dimS (rest A.challenges (trim (all n) A.head)) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨u,hu,hu'⟩ := dim_positive (rest_sub A.challenges h) pos
    exact hu' (A.faithful u hu)
  have := rest_loss A.challenges h
  have e := rank_nullity (all_sub n) A.linear
  rw [all_dim] at e
  omega

variable {verify : K → List Bool → Prop}

/-- Two seed values confine the linear header image to one binary line. -/
theorem double_rank (v : Valid A verify) (diff : ¬ constantSeed A) :
    dimS (project (all n) A.head) ≤ 1 := by
  obtain ⟨b,hb⟩ := Classical.not_forall.mp diff
  have h := two_tag_projection v.closed v.tags
    (Ne.symm hb) (typed A (zero n)) (typed A b)
  apply dim_line (project_sub (all_sub n) A.linear) (A.head b)
  rintro _ ⟨a,_,rfl⟩
  rcases h _ _ _ _ (typed A a) with ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩
  · exact Or.inl ((A.decode _ _ e1 e2 e3 e4).trans A.linear.z)
  · exact Or.inr (A.decode _ _ e1 e2 e3 e4)

omit [IsCharP K 2] in
theorem single_rank (v : Valid A verify) (same : constantSeed A) :
    dimS (project (all n) A.head) ≤ p := by
  have contains : ∀ a, trim (all n) A.third a → trim (all n) A.head a := by
    intro a ha
    have s := same a
    have z := A.thirdWord a (zero n) (ha.2.trans A.thirdLin.z.symm)
    obtain ⟨u1,v1⟩ := v.tags _ _ _ _ (typed A a)
    obtain ⟨u2,v2⟩ := v.tags _ _ _ _ (typed A (zero n))
    have e := A.decode (A.head a) (A.head (zero n)) s
      (by rw [u1,u2,s]) z (by rw [v1,v2,s,z])
    exact ⟨trivial,e.trans A.linear.z⟩
  have := dim_subset (trim_sub (all_sub n) A.thirdLin)
    (trim_sub (all_sub n) A.linear) contains
  have := rank_bound (all_sub n) A.thirdLin
  have := rank_nullity (all_sub n) A.linear
  omega

/-- If at most 3p + d/2 selector dimensions are lost, there is one
    seed, its entire verifier condition holds, and at least 3p
    dimensions are lost. Here w is the ambient selector width. -/
theorem good_header (v : Valid A verify)
    (width : w = 4*p + A.challenges.length * (2*k))
    (large : 2*w ≤ 2*n + 6*p + d)
    (pad : d+2 < 2*p) (enough : 3*p+d < k) :
    constantSeed A ∧ n + 3*p ≤ w ∧
      ∀ bits : List Bool, bits.length = A.challenges.length →
        verify (A.seed (A.head (zero n))) bits := by
  have cap := header_rank A
  have hs : constantSeed A := by
    apply Classical.byContradiction
    intro no
    have := double_rank A v no
    omega
  have := single_rank A v hs
  refine ⟨hs,by omega,?_⟩
  intro bits len
  exact good_from_selector A.head A.linear A.challenges A.faithful
    (by omega) (fun a => verify (A.seed a)) v.accepted (zero n) bits len


/-- Interface to the seed-specific Boolean circuit. Only for a constant
    successful seed does one need the linear parametrization of its
    X-image and the local hypotheses about the restricted Boolean bit. -/
def Factors (B : SeedGuard.Flat m w d r) (f : Word m → Bool) (h q : Nat) : Prop :=
  ∃ (j : Nat) (L : Word m → Word j) (g : Word j → Bool),
    Lin L ∧ (∀ z, ∃ x, L x = z) ∧ (∀ a, L a = zero j → B.X a = zero d) ∧
    (f = fun a => g (L a)) ∧ TagScore.Local h q g

/-- Composing the selector, the invalid-fiber estimate and the one-tag
    classification. The alternatives supplied by the actual outer circuit
    are invalidity at some fiber or pointwise validity everywhere. -/
theorem guarded_classification (B : SeedGuard.Flat m w d r) (f : Word m → Bool)
    (rank : n = wRank B) (width : w = 4*p + A.challenges.length * (2*k))
    (cases : Invalid B f ∨ Valid A verify)
    (factor : constantSeed A →
      (∀ bits : List Bool, bits.length = A.challenges.length →
        verify (A.seed (A.head (zero n))) bits) → Factors B f h q)
    (guard : 6*p+d < 2*r) (pad : d+2 < 2*p) (enough : 3*p+d < k)
    (hh : 2 ≤ h) (hq : 2*h ≤ q) (hd : d = 6*q) :
    TagScore.score f ≤ target w d r p ∧
    (TagScore.score f = target w d r p →
      constantSeed A ∧
      (∀ bits : List Bool, bits.length = A.challenges.length →
        verify (A.seed (A.head (zero n))) bits) ∧
      wRank B + 3*p = w ∧
      ∃ (j : Nat) (L : Word m → Word j) (g : Word j → Bool),
        Normal B f p h q L g ∧ m = j + wRank B + 2*r ∧ SeedEquality q g) := by
  rcases cases with bad | valid
  · have lt := invalid_strict B f bad guard
    exact ⟨Nat.le_of_lt lt,fun eq => (Nat.ne_of_lt lt eq).elim⟩
  by_cases large : 2*w ≤ 2*n + 6*p + d
  · obtain ⟨same,cap,good⟩ := good_header A valid width large pad enough
    obtain ⟨j,L,g,hl,onto,hx,hf,tests⟩ := factor same good
    have normal : Normal B f p h q L g := ⟨by omega,hl,onto,hx,hf,tests⟩
    have result := SeedGuard.classify B f (.single j L g normal) guard pad hh hq hd
    exact ⟨result.1,fun eq => ⟨same,good,result.2 eq⟩⟩
  · have lt := thin_strict B f (p := p) (by omega)
    exact ⟨Nat.le_of_lt lt,fun eq => (Nat.ne_of_lt lt eq).elim⟩

end Slice.Selector
