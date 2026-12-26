import DeltaEightData
namespace DeltaEight
open DeltaBase
abbrev Sig := Signal Nat
def raw (j x : Nat) := x.testBit j
def goal (x : Nat) :=
  ((raw 0 x && raw 1 x) ^^ (raw 5 x && raw 6 x)) &&
  (((raw 0 x && raw 2 x) ^^ (raw 3 x && raw 4 x)) ^^ (raw 5 x && raw 7 x))
def Faces (F : Sig) := ∀ x y : Nat, x &&& 215 = y &&& 215 → F x = F y → goal x = goal y
def Local (m : Nat) (f : Sig) := ∀ x y : Nat, x &&& m = y &&& m → f x = f y
end DeltaEight
