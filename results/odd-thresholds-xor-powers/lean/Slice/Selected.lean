import Slice.Charts
import Slice.CounterFamily
import Slice.Selector
import Slice.Gap

/-!
One outer function, with freely chosen seeds on different copies.
This file composes pointwise selector verification on affine restrictions,
the one-copy tests on the inner functions and the certificate calculation.
No hypothesis here concerns joint witnesses, hitting times, or the value
of an optimum. The field encodings and interior tables remain parameters.
-/
namespace Slice.Selected
open Slice.Block Slice.SeedGuard Slice.Layers Slice.Realize Slice.MachineColour
open Lean.Grind

variable {α : Type} {step : α → α} {a g : α}
  {m w D q r p k h n : Nat} {A : Tables α q}

/-- Free coordinates may mix with the interior coordinates on the
tested flat. The output need only factor through its actual X-projection. -/
theorem factor {f : Word (6*q) → Bool}
    (inner : Single step a g A 0 f)
    (B : Flat m w (6*q) r) (x : Word (6*q)) (cap : wRank B + 3*p ≤ w) :
    TagScore.score (Restriction f x B.X) ≤ target w (6*q) r p ∧
    (TagScore.score (Restriction f x B.X) = target w (6*q) r p →
      Shape step a g A (w-3*p+2*r) (Restriction f x B.X)) := by
  obtain ⟨j,u,z,hu,inj,hz,onto,fac⟩ := coordinates B.Xlin
  have ker : ∀ y, z y = zero j → B.X y = zero (6*q) := by
    intro y hy
    rw [fac,hy,hu.z]
  have lost := normal_loss B hz ker
  have pull : Restriction f x B.X = fun y => Restriction f x u (z y) := by
    funext y
    simp only [Restriction,fac]
  rw [pull]
  have eq := Charts.score_pull (Restriction f x u) hz onto
  obtain ⟨upper,tight⟩ := inner j x u hu inj
  unfold target
  refine ⟨by omega,?_⟩
  intro hit
  have sh := tight (by omega)
  simpa only [Nat.zero_add] using
    Charts.shape_pull (r:=w-3*p+2*r) sh hz onto (by omega)

/-- A single affine embedding of a padded bit suffices to lift every edge. -/
theorem embed {d t : Nat} {f : Word d → Bool} {F : Word D → Bool}
    {H : V α → Word q → Bool}
    (inner : EdgeAtlas step a g f H t) {u : Word d → Word D}
    (lin : Lin u) (inj : ∀ y, u y = zero D → y = zero d)
    (x : Word D) (val : ∀ y, F (xorWord x (u y)) = f y) :
    EdgeAtlas step a g F H t := by
  intro e legal
  obtain ⟨C⟩ := inner e legal
  refine ⟨⟨xorWord x (u C.anchor),fun i j v => u (C.emb i j v),?_,?_,?_,?_⟩⟩
  · rw [C.z,lin.z]
  · intro i j v i' j' v'
    rw [C.add,lin.add]
  · intro i j v eq
    exact C.inj i j v (inj _ eq)
  · intro i j v
    rw [assoc,← lin.add,val,C.value]

variable {K : Type} [Field K] [IsCharP K 2]

/-- At one occurrence, either there is an invalid fibre with known output
or all header values pass the pointwise challenge. For a constant seed,
read the output as that seed's function of the X input. -/
def Observed (p k : Nat) (B : Flat m w (6*q) r) (f : Word m → Bool)
    (verify : K → List Bool → Prop) (bits : K → Word (6*q) → Bool) :=
  Invalid B f ∨ ∃ (n : Nat) (C : Selector.Header K n p k),
    n = wRank B ∧ w = 4*p+C.challenges.length*(2*k) ∧
    Selector.Valid C verify ∧
    (Selector.constantSeed C → ∃ x, f =
      Restriction (bits (C.seed (C.head (zero n)))) x B.X)

variable {ℓ : Nat} {F : Word D → Bool}
  {bits : K → Word (6*q) → Bool} {verify : K → List Bool → Prop}

def Good (ℓ : Nat) (verify : K → List Bool → Prop) (s : K) :=
  ∀ l : List Bool, l.length = ℓ → verify s l

/-- A one-copy description of the selector. To keep the input format
independent of any specific bit packing, give the linear coordinates on
each tested flat and an embedding of one full good slice. -/
structure Data (step : α → α) (a g : α) (A : Tables α q)
    (F : Word D → Bool) (verify : K → List Bool → Prop)
    (bits : K → Word (6*q) → Bool) (w p k ℓ r h : Nat) : Prop where
  width : w = 4*p+ℓ*(2*k)
  guard : 6*p+6*q < 2*r
  pad : 6*q+2 < 2*p
  enough : 3*p+6*q < k
  hh : 2 ≤ h
  hq : 2*h ≤ q
  big : 4 < q
  screen : ∀ m x (u : Word m → Word D), Lin u →
    (∀ v, u v = zero D → v = zero m) →
    ∃ B : Flat m w (6*q) r, Observed p k B (Restriction F x u) verify bits
  tests : ∀ s, Good ℓ verify s → Charts.Whole A (bits s) ∧
    Charts.Core step a g A h (bits s)
  slice : ∃ (s : K) (H : V α → Word q → Bool) (x : Word D)
    (u : Word (6*q+(w-3*p+2*r)) → Word D),
    Good ℓ verify s ∧ EdgeAtlas step a g (bits s) H (2*q) ∧ Lin u ∧
    (∀ y, u y = zero D → y = zero _) ∧
    ∀ y, F (xorWord x (u y)) = bits s (back (w-3*p+2*r) y)

variable (data : Data step a g A F verify bits w p k ℓ r h)
include data

theorem single : Single step a g A (w-3*p+2*r) F := by
  intro m x u lin inj
  obtain ⟨B,obs⟩ := data.screen m x u lin inj
  rw [show 2*(3*q+(w-3*p+2*r)) = target w (6*q) r p by unfold target; omega]
  rcases obs with bad | ⟨n,C,rank,width,valid,table⟩
  · have lt := invalid_strict B _ bad data.guard
    exact ⟨Nat.le_of_lt lt,fun e => (Nat.ne_of_lt lt e).elim⟩
  by_cases high : 2*w ≤ 2*n + 6*p + 6*q
  · obtain ⟨same,cap,good⟩ :=
      Selector.good_header C valid width high data.pad data.enough
    have len : ℓ = C.challenges.length := by
      have hk : 0 < 2*k := by have := data.enough; omega
      exact Nat.eq_of_mul_eq_mul_right hk
        (Nat.add_left_cancel (data.width.symm.trans width))
    obtain ⟨whole,core⟩ := data.tests _ (fun t ht => good t (ht.trans len))
    obtain ⟨y,eq⟩ := table same
    rw [eq]
    exact factor (Charts.single_core data.hh data.hq whole core) B y (by omega)
  · have lt := thin_strict B (Restriction F x u) (p:=p) (by omega)
    exact ⟨Nat.le_of_lt lt,fun e => (Nat.ne_of_lt lt e).elim⟩

omit [IsCharP K 2] in
theorem atlas : ∃ H : V α → Word q → Bool,
    EdgeAtlas step a g F H (2*q+(w-3*p+2*r)) := by
  obtain ⟨s,H,x,u,_,edge,lin,inj,val⟩ := data.slice
  exact ⟨H,embed (Charts.atlas_padded edge (w-3*p+2*r)) lin inj x val⟩

/-- Neither direction of Transfer.Interface is assumed. -/
theorem transfer (fixed : Bool) :
    Transfer.Interface step a g (Sharp.Equality F fixed) := by
  obtain ⟨H,edge⟩ := atlas data
  exact Sharp.interface_of_local (single data) data.big edge fixed

theorem finite_iff (fixed : Bool) (fix : step g = g) :
    (∃ j, j%2=1 ∧ Sharp.Equality F fixed j) ↔ Hits step g a :=
  Transfer.finite_iff fix (transfer data fixed)

theorem exact (fixed : Bool) (fix : step g = g) (hit : TraceLength.First step a g n) :
    CounterFamily.First F fixed (2 * max n 1 + 1) :=
  ⟨by omega,Transfer.exact_threshold fix (transfer data fixed) hit⟩

theorem recover {s N L num den : Nat} {fixed : Bool} (fix : step g = g)
    (hit : TraceLength.First step a g N) (slack : n+2 ≤ s)
    (gap : N ≤ 2^s ∨ 2^(s*s) ≤ N) (first : CounterFamily.First F fixed L)
    (est : Gap.Estimates n L num den) :
    num < 2^(2*s)*den ↔ N ≤ 2^s :=
  Gap.recover fix (transfer data fixed) hit slack gap first.1 first.2.1 first.2.2 est

end Slice.Selected
