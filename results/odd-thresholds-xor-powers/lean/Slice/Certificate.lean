import Slice.Transfer

/-! Witnesses on disjoint copies of the *same* Boolean function.
Each input occurrence has an independent translation. Its linear map may use
all m parameters. Joint injectivity is the dimension condition. -/
namespace Slice.Certificate
open Slice.Block

def Copy {D m : Nat} (f : Word D → Bool) (b : Piece m) : Prop :=
  ∃ (h : Word m → Word D) (lin : Lin h) (offset : Word D),
    b = ⟨D,1,h,fun x => f (xorWord offset x),lin⟩

def T {D : Nat} (f : Word D → Bool) (k : Nat) (fixed : Bool) (n : Nat) : Prop :=
  ∃ (m : Nat) (bs : List (Piece m)), bs.length = n ∧ n*k ≤ m ∧
    (∀ b ∈ bs, Copy f b) ∧ faithful bs ∧ flatOutput bs ∧
    (fixed = true → ∀ x, board bs x = board bs (zero m))

end Slice.Certificate
