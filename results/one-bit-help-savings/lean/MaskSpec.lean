import Ports

namespace MaskSpec
open List HalfFamily

def q (x : Bits) : Bool :=
  let a := x[2]?.getD false ^^ x[3]?.getD false
  let b := x[0]?.getD false ^^ x[3]?.getD false
  let c := b && !a
  let e := x[0]?.getD false ^^ a
  let f := x[1]?.getD false && !e
  c || f

def raw : List Nat := [0, 0xaaaa, 0xcccc, 0xf0f0, 0xff00]

def codes (x y : Nat) : List Nat :=
  [0, x, y, x &&& y, x ||| y, x ^^^ y, x ^^^ (x &&& y), y ^^^ (x &&& y)]

def step (s : List Nat) (u : Nat) : Prop := ∃ x ∈ s, ∃ y ∈ s, u ∈ codes x y

def reach (s : List Nat) : Nat → Nat → Prop
  | 0,t => t ∈ s
  | j+1,t => ∃ u, step s u ∧ reach (u::s) j t

end MaskSpec
