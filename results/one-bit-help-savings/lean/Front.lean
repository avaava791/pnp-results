import Budget
import Ports

namespace Front
open List Cone HalfFamily Cut
variable {V : Type}

/-- Feasibility over all realizations of the actual input/output relation.
    b, g and h are external limits, never measured on a representative. -/
def Can (ids : List V) (n : Nat) (f : V → Bits → Bool) (b : Nat) (g : V → Nat)
    (h : Nat) : Prop :=
  ∃ P : Plan V, P.out.length ≤ b ∧ P.gates.length ≤ h ∧
    (∀ i ∈ ids, (P.localD i).gates.length ≤ g i) ∧ Essential.Correct P ids n f

def task (u v : List Nat) (leaf : V → Nat) (i : V) (x : Bits) :=
  Ports.target [u,v,[leaf i]] x

theorem ext {ids : List V} {n b h : Nat} {g : V → Nat} {f r : V → Bits → Bool}
    (same : ∀ x ∈ cube n, ∀ i ∈ ids, f i x = r i x) :
    Can ids n f b g h ↔ Can ids n r b g h := by
  constructor
  · rintro ⟨P,l,c,d,ok⟩
    exact ⟨P,l,c,d,fun x hx i hi => (ok x hx i hi).trans (same x hx i hi)⟩
  · rintro ⟨P,l,c,d,ok⟩
    exact ⟨P,l,c,d,fun x hx i hi => (ok x hx i hi).trans (same x hx i hi).symm⟩

theorem relax {ids : List V} {n b b' h h' : Nat} {g : V → Nat} {f : V → Bits → Bool}
    (a : Can ids n f b g h) (w : b ≤ b') (fee : h ≤ h') : Can ids n f b' g h' := by
  obtain ⟨P,l,c,d,ok⟩ := a
  exact ⟨P,Nat.le_trans l w,Nat.le_trans c fee,d,ok⟩

end Front
