import Slice.Global

namespace Slice
variable {n h : Nat}

theorem dist_flip (x y : Word n) : dist x y + dist x (flip y) = n := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih =>
    cases y with
    | cons c y => have := ih y; cases b <;> cases c <;> simp [dist, flip] <;> omega

theorem signed_flip (x y : Word n) : signed x (flip y) = -signed x y := by
  have := dist_flip x y
  unfold signed; omega

def isum : {r : Nat} → (Word r → Int) → Int
  | 0, f => f .nil
  | _+1, f => isum (fun z => f (.cons false z)) + isum (fun z => f (.cons true z))

theorem isum_neg (f : Word h → Int) : isum (fun z => -f z) = -isum f := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [isum, ih, Int.neg_add]

theorem walsh_signed (x : Word h → Word n) (y : Word n) (l : Word h) :
    walsh (fun z => signed (x z) y) l = isum (fun z => signed (x z) (oriented l z y)) := by
  induction l with
  | nil => rfl
  | @cons h b l ih =>
    have h0 (z : Word h) : oriented (.cons b l) (.cons false z) y = oriented l z y := by
      simp [oriented, dot]
    have h1 (z : Word h) : signed (x (.cons true z)) (oriented (.cons b l) (.cons true z) y)
          = if b then -signed (x (.cons true z)) (oriented l z y)
            else signed (x (.cons true z)) (oriented l z y) := by
      cases b <;> unfold oriented <;> cases e : dot l z <;> simp [dot, e, signed_flip]
    rw [walsh, isum]
    simp only [h0, h1, ih (fun z => x (.cons false z)), ih (fun z => x (.cons true z))]
    cases b <;> simp [isum_neg, Int.sub_eq_add_neg]

theorem isum_errors (x y : Word h → Word n) :
    isum (fun z => signed (x z) (y z)) =
      ((n * 2^h : Nat) : Int) - 2 * (total (fun z => dist (x z) (y z)) : Int) := by
  induction h with
  | zero => simp [isum, signed, total]
  | succ h ih =>
    rw [isum, total]
    rw [ih (fun z => x (.cons false z)) (fun z => y (.cons false z)),
        ih (fun z => x (.cons true z)) (fun z => y (.cons true z))]
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem score_eq (x : Word h → Word n) (y : Word n) (l : Word h) :
    score x y l =
      sq (((n * 2^h : Nat) : Int) - 2 * (total (fun z => dist (x z) (oriented l z y)) : Int)) := by
  unfold score
  rw [walsh_signed, isum_errors x (fun z => oriented l z y)]

end Slice
