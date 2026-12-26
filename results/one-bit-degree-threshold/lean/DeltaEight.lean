import DeltaEightFace
import DeltaEightTree

namespace DeltaEight
open Cone DeltaForm DeltaSpec DeltaCore

/-- Pinning any one of the four coefficients to zero leaves eight
    essential inputs. One duplicated wire does not suffice. -/
theorem lower (C : Circuit) (i : Nat) (hi : i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8)
    (ok : ∀ x y : Vec, x i = false → y i = false →
      (∀ a < 9, a ≠ 3 → a ≠ 6 → x a = y a) →
      value C 9 x = value C 9 y → target 3 x = target 3 y) :
    9 ≤ C.gates.length :=
  lower_of_estimate estimate C i hi ok

end DeltaEight
