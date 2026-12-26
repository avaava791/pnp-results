import Cone

namespace DeltaSpec
open Cone

def nl (g : Gate) : Bool :=
  (g.op false false ^^ g.op false true) ^^ (g.op true false ^^ g.op true true)

def value (C : Circuit) (n : Nat) (x : Nat → Bool) : Bool :=
  eval C ((List.range n).map x) []

def put (a : Nat) (x z : Nat → Bool) (i : Nat) : Bool :=
  if a ≤ i ∧ i ≤ a+2 then x i else z i

end DeltaSpec
