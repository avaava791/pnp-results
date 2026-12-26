import DeltaForm
import DeltaSpec
namespace DeltaMixed
open DeltaForm DeltaSpec Cone

def target (t : Nat) (z : Vec) :=
  ((sum t 1 z ^^ z (3*t+3)) ^^ (z (3*t+4) && z (3*t))) &&
  ((sum t 2 z ^^ z (3*t+2)) ^^ (z (3*t+4) && z (3*t+1)))

def Omits (C : Circuit) (t : Nat) :=
  ∀ z w : Vec, (∀ i < 3*t+3, z i = w i) →
    value C (3*t+5) z = value C (3*t+5) w → target t z = target t w

end DeltaMixed
