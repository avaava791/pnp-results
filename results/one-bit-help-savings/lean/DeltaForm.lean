import DeltaSpec

namespace DeltaForm
open Cone DeltaSpec
abbrev Vec := Nat → Bool

def term (j c : Nat) (x : Vec) : Bool := x (3*j) && x (3*j+c)
def sum : Nat → Nat → Vec → Bool
  | 0, _, _ => false
  | t+1, c, x => sum t c x ^^ term t c x

def pair (t : Nat) (x : Vec) (h k : Bool) (i : Nat) : Bool :=
  if i = 3*t then h else if i = 3*t+1 then k else x i

def Anchored (C : Circuit) (t : Nat) : Prop :=
  ∀ x : Vec, ∃ b : Bool, ∀ h k : Bool,
    value C (3*t+2) (pair t x h k) =
      (((h ^^ sum t 1 x) && (k ^^ sum t 2 x)) ^^ b)

end DeltaForm
