import Slice.SeedGuard

/-!
A list of binary inner products attains every prescribed output vector
on a flat of codimension strictly below the width of one half-pair.
All projections are taken from the same affine parameter space. No
independence assumptions between the pairs are made.
-/
namespace Slice.Challenge
open Slice.Block Slice.SeedGuard

variable {m k : Nat}

structure Token (m k : Nat) where
  left : Word m → Word k
  right : Word m → Word k
  x : Word k
  y : Word k
  linL : Lin left
  linR : Lin right

def value (p : Token m k) (a : Word m) :=
  dot (xorWord p.x (p.left a)) (xorWord p.y (p.right a))

def step (p : Token m k) (P : Word m → Prop) :=
  trim (trim P p.left) p.right

def rest : List (Token m k) → (Word m → Prop) → (Word m → Prop)
  | [], P => P
  | p::ps, P => rest ps (step p P)

theorem step_sub (p : Token m k) {P : Word m → Prop} (hp : Sub P) :
    Sub (step p P) := trim_sub (trim_sub hp p.linL) p.linR

theorem rest_sub (ps : List (Token m k)) {P : Word m → Prop} (hp : Sub P) :
    Sub (rest ps P) := by
  induction ps generalizing P with
  | nil => exact hp
  | cons p ps ih => exact ih (step_sub p hp)

theorem step_balance (p : Token m k) {P : Word m → Prop} (hp : Sub P) :
    dimS P = dimS (step p P) + dimS (project P p.left)
      + dimS (project (trim P p.left) p.right) := by
  have h1 := rank_nullity hp p.linL
  have h2 := rank_nullity (trim_sub hp p.linL) p.linR
  unfold step
  omega

theorem step_loss (p : Token m k) {P : Word m → Prop} (hp : Sub P) :
    dimS P ≤ dimS (step p P) + 2*k := by
  have := (dimS_spec (project_sub hp p.linL)).1
  have := (dimS_spec (project_sub (trim_sub hp p.linL) p.linR)).1
  have := step_balance p hp
  omega

theorem rest_loss (ps : List (Token m k)) {P : Word m → Prop} (hp : Sub P) :
    dimS P ≤ dimS (rest ps P) + ps.length * (2*k) := by
  induction ps generalizing P with
  | nil => simp [rest]
  | cons p ps ih =>
    have := step_loss p hp
    have := ih (step_sub p hp)
    rw [rest,List.length_cons,Nat.succ_mul]
    omega

theorem shift (p : Token m k) (a u : Word m) :
    value p (xorWord a u) =
      dot (xorWord (xorWord p.x (p.left a)) (p.left u))
          (xorWord (xorWord p.y (p.right a)) (p.right u)) := by
  simp only [value,p.linL.add,p.linR.add,assoc]

theorem step_fixed (p : Token m k) {P : Word m → Prop} (a : Word m)
    {u : Word m} (hu : step p P u) :
    value p (xorWord a u) = value p a := by
  rw [shift,hu.1.2,hu.2,add0,add0]
  rfl

/-- A constant inner product on an affine projection constrains that
    projection to dimension at most k, regardless of the offset. -/
theorem constant_bound (p : Token m k) {P : Word m → Prop} (hp : Sub P)
    (a : Word m) (fixed : ∀ u, P u → value p (xorWord a u) = value p a) :
    dimS P ≤ dimS (step p P) + k := by
  have bound := orthogonal_dim
    (project_sub (trim_sub hp p.linL) p.linR) (project_sub hp p.linL) (by
      rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      have e : (value p (xorWord a (xorWord u v)) ^^ value p (xorWord a v))
          = (value p (xorWord a u) ^^ value p a) := by
        rw [fixed _ (hp.add hu hv.1),fixed v hv.1,fixed u hu]
      rw [shift,shift p a v,shift p a u,p.linL.add,p.linR.add] at e
      have h := guard_cross _ _ _ _ _ _ e
      rw [hv.2,dot_zero] at h
      exact h)
  have := step_balance p hp
  omega

theorem choose_bit (p : Token m k) {P : Word m → Prop} (hp : Sub P)
    (a : Word m) (large : dimS (step p P) + k < dimS P) (bit : Bool) :
    ∃ u, P u ∧ value p (xorWord a u) = bit := by
  apply Classical.byContradiction
  intro no
  have missBit (u : Word m) (hu : P u) : value p (xorWord a u) ≠ bit :=
    fun e => no ⟨u,hu,e⟩
  have hz : value p a ≠ bit := by simpa using missBit _ hp.z
  have unique : ∀ c d b : Bool, c ≠ b → d ≠ b → c = d := by decide
  have le := constant_bound p hp a (fun u hu => unique _ _ _ (missBit _ hu) hz)
  exact Nat.not_le_of_gt large le

/-- The rank hypothesis is equivalent to codimension less than k in
    the space of all projected challenge pairs. At each step the drop
    in rank is bounded by the width of the pair fixed at that step. -/
theorem all_challenges (ps : List (Token m k)) {P : Word m → Prop} (hp : Sub P)
    (a : Word m)
    (large : dimS (rest ps P) + ps.length * (2*k) < dimS P + k)
    (bits : List Bool) (len : bits.length = ps.length) :
    ∃ u, P u ∧ ps.map (fun p => value p (xorWord a u)) = bits := by
  induction ps generalizing P a bits with
  | nil =>
    cases bits with
    | nil => exact ⟨_,hp.z,rfl⟩
    | cons _ _ => simp at len
  | cons p ps ih =>
    cases bits with
    | nil => simp at len
    | cons bit bits =>
      rw [rest,List.length_cons,Nat.succ_mul] at large
      have upper := rest_loss ps (step_sub p hp)
      have loss := step_loss p hp
      obtain ⟨u,hu,hbit⟩ := choose_bit p hp a (by omega) bit
      obtain ⟨v,hv,htail⟩ := ih (step_sub p hp) (xorWord a u)
        (by omega) bits (by simpa using len)
      refine ⟨xorWord u v,hp.add hu hv.1.1,?_⟩
      rw [← assoc,List.map_cons,step_fixed p _ hv,hbit,htail]


/-- A header and all challenge pairs form a jointly injective affine
    parametrization. A header may contain unused coordinates. Its offset
    is absorbed into the verifier. If the selector costs fewer than k
    equations, every attained header passes every challenge. -/
theorem good_from_selector {n : Nat} (head : Word m → Word n) (hl : Lin head)
    (ps : List (Token m k))
    (joint : ∀ u, rest ps (trim (all m) head) u → u = zero m)
    (large : n + ps.length * (2*k) < m+k)
    (verify : Word n → List Bool → Prop)
    (ok : ∀ z, verify (head z) (ps.map fun p => value p z))
    (a : Word m) (bits : List Bool) (len : bits.length = ps.length) :
    verify (head a) bits := by
  have hp := trim_sub (all_sub m) hl
  have r0 : dimS (rest ps (trim (all m) head)) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨u,hu,hu'⟩ := dim_positive (rest_sub ps hp) h
    exact hu' (joint _ hu)
  have h := rank_bound (all_sub m) hl
  rw [all_dim] at h
  obtain ⟨u,hu,hb⟩ := all_challenges ps hp a (by omega) bits len
  have res := ok (xorWord a u)
  rw [hl.add,hu.2,add0,hb] at res
  exact res

end Slice.Challenge
