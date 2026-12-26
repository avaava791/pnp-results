/- Small kernel-reduced regression checks, separate from the general proof. -/
import RawMachine

namespace MultiBridge
def printer (tick : ℕ) (b : Bool) : Desc :=
  (((0,0),0,[((0,none,[]),(none,[],some b,none))]), tick, 0)
-- One work tape. Write true at 0, visit -1, return, read it and halt.
def roundTrip : Desc :=
  (((1,2),0,[
    ((0,none,[none]), (none,[(some (some true),some false)],none,some 1)),
    ((1,none,[none]), (none,[(none,some true)],none,some 2)),
    ((2,none,[some true]), (none,[],some false,none))]), 4, 0)
theorem one_tick : ok (result (printer 1 true) []) true := by
  unfold ok
  decide +kernel
theorem timeout : ¬ok (result (printer 0 true) []) true := by
  unfold ok
  decide +kernel
theorem wrong_bit : ¬ok (result (printer 4 false) []) true := by
  unfold ok
  decide +kernel
theorem beyond_left : ok (result roundTrip []) false := by
  unfold ok
  decide +kernel
theorem erase :
    readCell (writeMove (writeMove empty (some (some true),none)) (some none,none)) = none :=
  rfl

theorem no_write :
    readCell (writeMove (writeMove empty (some (some true),none)) (none,none)) = some true :=
  rfl

theorem input_boundaries :
    (move 0 1 (some true), move 1 0 (some false), inSym [false] 0, inSym [true] 2) =
      (1,0,none,none) := rfl

end MultiBridge
