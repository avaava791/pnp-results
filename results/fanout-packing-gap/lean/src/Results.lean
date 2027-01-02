module
public import Resource
public import Triangle
@[expose] public section
namespace Build
open Enumeration

theorem oddExact (m q : Nat) :
    IsGreatest (spectrum (2*m+1) (2*q+1)) (m*(q+1)+(2*q+1)) := by
  rw [← Lower.odd_odd]
  exact dagMaximum _ _ (by omega)

theorem twoExact (r : Nat) (hr : 0 < r) :
    IsGreatest (spectrum 2 r) (r+(r+2)/3) := by
  rw [← Triangle.two r hr]
  exact dagMaximum _ _ hr

theorem threeExact (r : Nat) (hr : 0 < r) :
    IsGreatest (spectrum 3 r) ((r+2)/2+r) := by
  rw [← Lower.three r hr]
  exact dagMaximum _ _ hr

theorem fifteenOdd (m : Nat) : IsGreatest (spectrum (2*m+1) 15) (8*m+15) := by
  simpa [Nat.mul_comm] using oddExact m 7

#print axioms oddExact
#print axioms twoExact
#print axioms threeExact
#print axioms fifteenOdd
end Build
