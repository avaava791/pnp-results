import LimitRate
import SevenShrink

namespace LiftSpec
open List HalfFamily Cone

def Agree (i j : Nat) (x y : Bits) :=
  ∀ a < 4, a ≠ i → a ≠ j → x[a]? = y[a]?

def response (f : Bits → Bool) (a : Nat) (x : Bits) := (f x,f (flip x a))

def Three (f : Bits → Bool) (a : Nat) (x y z : Bits) :=
  response f a x ≠ response f a y ∧ response f a x ≠ response f a z ∧
    response f a y ≠ response f a z

end LiftSpec
