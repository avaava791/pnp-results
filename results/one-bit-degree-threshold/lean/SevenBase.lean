import TripleTouch
import ShrinkCore

namespace SevenBase
open List HalfFamily Cone Ports

def q (x : Bits) : Bool :=
  let g := x[0]?.getD false ^^ x[1]?.getD false ^^ x[2]?.getD false
  ((g && x[3]?.getD false) ^^ x[4]?.getD false) &&
  ((g ^^ x[5]?.getD false) || x[6]?.getD false)

def small (x : Bits) : Bool :=
  let g := x[0]?.getD false
  ((g && x[1]?.getD false) ^^ x[2]?.getD false) &&
  ((g ^^ x[3]?.getD false) || x[4]?.getD false)

def embed (u : Nat) (x : Bits) : Bits :=
  [decide (u=0) && x[0]?.getD false,decide (u=1) && x[0]?.getD false,
    decide (u=2) && x[0]?.getD false] ++ x.tail

theorem ok {u : Nat} (hu : u ≤ 2) (x : Bits) : q (embed u x) = small x := by
  have e : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases e with rfl|rfl|rfl <;> cases x <;> simp [q,small,embed]

theorem mem {x : Bits} (hx : x ∈ cube 5) (u : Nat) : embed u x ∈ cube 7 := by
  simp [embed,cube_mem,(cube_mem _ _).mp hx]

def first : Circuit :=
  ⟨[⟨Bool.xor,.gate 0,.input 2⟩,⟨Bool.xor,.input 0,.input 1⟩],.gate 0⟩

def last : Circuit :=
  ⟨[⟨Bool.and,.gate 2,.gate 0⟩,⟨Bool.or,.gate 0,.input 6⟩,
    ⟨Bool.xor,.message 0,.input 5⟩,⟨Bool.xor,.gate 0,.input 4⟩,
    ⟨Bool.and,.message 0,.input 3⟩],.gate 0⟩

theorem cheap : One 7 q 5 2 := ⟨first,last,by decide,by decide,fun _ _ => rfl⟩

theorem upper : TailMin.solo 7 q ≤ 7 := ScalarCost.bound cheap

theorem zero : q (CenterPlan.base 7) = false := rfl

end SevenBase
