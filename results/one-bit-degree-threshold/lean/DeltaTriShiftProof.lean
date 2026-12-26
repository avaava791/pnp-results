import DeltaShift00
import DeltaShift01
import DeltaShift10
import DeltaShift11

/- All four shifts have unconditional lower bounds. The closure proofs
   in the four imported modules are checked inside the Lean kernel. -/
namespace DeltaTriCheck

theorem shifted_lower {C : Cone.Circuit} {p q : Bool}
    (ok : Encodes C 6 0 2 (shifted p q)) : 8 ≤ C.gates.length := by
  cases p <;> cases q
  · exact DeltaShift00.lower ok
  · exact DeltaShift01.lower ok
  · exact DeltaShift10.lower ok
  · exact DeltaShift11.lower ok

end DeltaTriCheck
