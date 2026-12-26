import Polynomial
namespace Four
open List

def binaryCert (p : List Nat) :=
  decide (52 ≤ p[0]?.getD 0 ∧ 24 ≤ p[1]?.getD 0 ∧ 2 ≤ p[2]?.getD 0)

def triangleCert (p : List Nat) :=
  decide (132 ≤ p[0]?.getD 0 ∧ 72 ≤ p[1]?.getD 0)

def test3 (a b c d : Nat) := decide (30 ≤ (poly 3 [a,b,c,d] 15)[0]?.getD 0)

def test4 (a b c d : Nat) :=
  let p := poly 4 [a,b,c,d] 15
  binaryCert p || (decide (8 ≤ d) && triangleCert p)

def check (f : Nat → Nat → Nat → Nat → Bool) (n a : Nat) :=
  (range n).all fun b => a > b || (range n).all fun c =>
    b > c || (range n).all fun d => c > d || f a b c d

set_option maxHeartbeats 4000000 in
theorem checked3 : ∀ a ∈ range 8, check test3 8 a = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem checked4 : ∀ a ∈ range 12, check test4 12 a = true := by
  decide +kernel
end Four
