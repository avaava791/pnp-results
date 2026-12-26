import DeltaTriCheck

namespace DeltaTriCheck

def targetShear (x : Nat → Bool) : Bool :=
  let h := x 0
  let k := x 1
  let u := x 2
  let p := u && x 3
  (h && k) ^^ (h && p) ^^ (k && (p ^^ u))

private def colsShear : List Nat :=
  [0x67fbc72000704905c1ee0597f81ff,
   0x390e7f0950d0120000b69ca17ffff,
   0x5ef5b8bdeb71e3f802f7adc78fe00,
   0x67f9c0cff381fc00033fce07f0000]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 20000 in
private theorem checkedShear :
    Certificate targetShear 4 0 1 23 4 1 colsShear := by
  unfold Certificate
  decide +kernel

theorem lowerShear {C : Cone.Circuit}
    (ok : Encodes C 4 0 1 targetShear) : 5 ≤ C.gates.length :=
  estimate ok checkedShear

end DeltaTriCheck
