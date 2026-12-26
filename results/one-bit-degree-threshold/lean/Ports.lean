import Plan

namespace Ports
open List Cone HalfFamily

/-- Single noninteractive port, two disjoint binary DAGs. Either stage
    may read every raw input. The tail only receives the bank's bit. -/
def One (n : Nat) (f : Bits → Bool) (g h : Nat) : Prop :=
  ∃ E D : Circuit, E.gates.length ≤ h ∧ D.gates.length ≤ g ∧
    ∀ x ∈ cube n, eval D x [eval E x []] = f x

def atom (x : Bits) : List Nat → Bool
  | [] => true
  | a::s => x[a]?.getD false && atom x s

def mix (x : Bits) : List (List Nat) → Bool
  | [] => false
  | a::p => atom x a ^^ mix x p

def target (p : List (List Nat)) (x : Bits) := mix x p

structure Shape (p : List (List Nat)) (n d : Nat) : Prop where
  distinct : p.flatten.Nodup
  inside : ∀ a ∈ p.flatten, a < n
  size : ∀ u ∈ p, u.length = d
  full : p.flatten.length = n
  pos : 0 < d

/-- The three tests used to force whole blocks across a one-bit cut. -/
structure Corners (p : List (List Nat)) (n : Nat) (f : Bits → Bool) : Prop where
  base : ∀ a ∈ p.flatten, f (flip (replicate n true) a) ≠ f (replicate n true)
  same : ∀ u ∈ p, ∀ x ∈ u, ∀ y ∈ u, x ≠ y →
    f (flip (flip (replicate n true) y) x) = f (flip (replicate n true) y)
  other : ∀ u ∈ p, ∀ x ∈ u, ∀ z ∈ p.flatten, z ∉ u →
    f (flip (flip (replicate n true) z) x) ≠ f (flip (replicate n true) z)

theorem ext {n g h : Nat} {f r : Bits → Bool} (same : ∀ x ∈ cube n, f x = r x) :
    One n f g h ↔ One n r g h := by
  constructor
  · rintro ⟨E,D,e,d,ok⟩
    exact ⟨E,D,e,d,fun x hx => (ok x hx).trans (same x hx)⟩
  · rintro ⟨E,D,e,d,ok⟩
    exact ⟨E,D,e,d,fun x hx => (ok x hx).trans (same x hx).symm⟩

end Ports
