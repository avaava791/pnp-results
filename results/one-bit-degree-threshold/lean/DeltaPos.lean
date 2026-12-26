import DeltaSpec

namespace DeltaCases
open Cone DeltaSpec

def ctrl (C : Circuit) (i : Nat) (v : Bool) :=
  ∃ g ∈ C.gates, nl g = true ∧
    ((g.left = .input i ∧ ∀ b, g.op v b = g.op v false) ∨
     (g.right = .input i ∧ ∀ b, g.op b v = g.op false v))

def coeff (t i : Nat) :=
  i = 3*t+1 ∨ i = 3*t+2 ∨ i = 3*t+4 ∨ i = 3*t+5

def entry (t : Nat) (a b c d : Bool) (i : Nat) :=
  if i = 3*t+1 then a else if i = 3*t+2 then b else if i = 3*t+4 then c else d

end DeltaCases
