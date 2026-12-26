import Slice.Uniform

namespace Slice
variable {n m h : Nat}

def sq (a : Int) := a.natAbs * a.natAbs

theorem squares (a b : Int) : sq (a+b) + sq (a-b) = 2 * (sq a + sq b) := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_add, Int.natCast_mul 2, Int.natCast_add]
  simp only [sq, Int.natAbs_mul_self,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega

/-- Walsh transform, unnormalized. The first argument of each butterfly
    comes from suffixes beginning with zero. -/
def walsh : {s : Nat} → (Word s → Int) → Word s → Int
  | 0, f, _ => f .nil
  | _+1, f, .cons b l =>
    let x := walsh (fun z => f (.cons false z)) l
    let y := walsh (fun z => f (.cons true z)) l
    if b then x-y else x+y

theorem parseval (f : Word h → Int) :
    total (fun l => sq (walsh f l)) = 2^h * total (fun z => sq (f z)) := by
  induction h with
  | zero => simp [total, walsh]
  | succ h ih =>
    simp only [total, walsh, Bool.false_eq_true, ↓reduceIte]
    rw [← total_add]
    simp only [squares, total_scale, total_add, ih, Nat.pow_succ, Nat.mul_add]
    simp only [Nat.mul_comm (2^h) 2, Nat.mul_assoc]

def signed (x y : Word n) : Int := (n : Int) - 2*(dist x y : Int)

theorem moment (x : Word n) (a : Int) :
    total (fun y => sq (a + signed x y)) = 2^n * (n + sq a) := by
  induction x generalizing a with
  | nil => simp [total, signed, dist]
  | @cons n b x ih =>
    have hs (c : Bool) (y : Word n) :
        a + signed (.cons b x) (.cons c y) =
        (if b = c then a+1 else a-1) + signed x y := by
      unfold signed
      simp only [dist]
      split <;> omega
    have hh := squares a 1
    rw [show sq 1 = 1 by rfl] at hh
    cases b <;>
      simp only [total, hs, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ih,
        Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add] <;>
      congr 1 <;> omega

theorem variance (x : Word n) :
    total (fun y => sq (signed x y)) = 2^n * n := by
  simpa [show sq 0 = 0 by rfl] using moment x 0

def flip : {s : Nat} → Word s → Word s
  | 0, _ => .nil
  | _+1, .cons b v => .cons (!b) (flip v)

theorem flip_total (g : Word n → Nat) : total (fun y => g (flip y)) = total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, flip, Bool.not_false, Bool.not_true]
    rw [ih (fun w => g (.cons true w)), ih (fun w => g (.cons false w)), Nat.add_comm]

def oriented (l z : Word h) (y : Word n) := if dot l z then flip y else y

theorem oriented_total (l z : Word h) (g : Word n → Nat) :
    total (fun y => g (oriented l z y)) = total g := by
  unfold oriented
  cases dot l z
  · rfl
  · exact flip_total g


def energy (p : Word h → Word m → Word n) (y : Word n) (l : Word h) :=
  total (fun u => sq (walsh (fun z => signed (p z u) y) l))

theorem energy_sum (p : Word h → Word m → Word n) :
    total (fun y => total (energy p y)) = 2^n * (2^h * (2^m * n * 2^h)) := by
  have step (y : Word n) : total (energy p y) =
      total (fun u => 2^h * total (fun z => sq (signed (p z u) y))) := by
    unfold energy
    rw [total_swap (fun l u => sq (walsh (fun z => signed (p z u) y) l))]
    simp only [parseval]
  simp only [step]
  rw [total_swap (fun y u => 2^h * total (fun z => sq (signed (p z u) y)))]
  have one (u : Word m) : total (fun y => 2^h * total (fun z => sq (signed (p z u) y))) =
      2^h * (2^h * (2^n * n)) := by
    rw [total_scale, total_swap (fun y z => sq (signed (p z u) y))]
    simp only [variance, total_const]
  simp only [one, total_const]
  ac_rfl

def localCost (c : Word h → Word n → Nat) (y : Word n) (l : Word h) :=
  total (fun z => c z (oriented l z y))

theorem local_sum (c : Word h → Word n → Nat) (hc : ∀ z, total (c z) < 2^n) :
    total (fun y => total (localCost c y)) < 2^n * (2^h * 2^h) := by
  have h1 (l : Word h) : total (fun y => localCost c y l) < 2^h * 2^n := by
    unfold localCost
    rw [total_swap (fun y z => c z (oriented l z y))]
    simp only [oriented_total]
    have hh := total_mono (fun z => show total (c z) + 1 ≤ 2^n from hc z)
    rw [total_add, total_const, total_const] at hh
    have := Nat.two_pow_pos h
    omega
  rw [total_swap (localCost c)]
  have hh := total_mono (fun l => show total (fun y => localCost c y l) + 1 ≤ 2^h * 2^n from h1 l)
  rw [total_add, total_const, total_const] at hh
  rw [show 2^n * (2^h * 2^h) = 2^h * (2^h * 2^n) by ac_rfl]
  have := Nat.two_pow_pos h
  omega

/-- One target with simultaneous local cost and global mean-square control.
    Both p and c are fixed before the choice of either component. -/
theorem joint (p : Word h → Word m → Word n) (hn : 0 < n)
    (c : Word h → Word n → Nat) (hc : ∀ z, total (c z) < 2^n) :
    ∃ y : Word n, ∃ l : Word h,
      localCost c y l < 2 * 2^h ∧ energy p y l < 2^m * n * (2 * 2^h) := by
  let B := 2^m * n
  have hp : 0 < B := Nat.mul_pos (Nat.two_pow_pos _) hn
  let J := fun y l => B * localCost c y l + energy p y l
  have hj : total (fun y => total (J y)) < 2^n * (2^h * (B * (2 * 2^h))) := by
    simp only [J, total_add, total_scale, energy_sum]
    have hl := Nat.mul_lt_mul_of_pos_left (local_sum c hc) hp
    have he : 2^n * (2^h * (2^m * n * 2^h)) = B * (2^n * (2^h * 2^h)) := by
      unfold B; ac_rfl
    rw [he, show 2^n * (2^h * (B * (2 * 2^h))) = 2 * (B * (2^n * (2^h * 2^h))) by ac_rfl]
    omega
  obtain ⟨y, hy⟩ := small_point hj
  obtain ⟨l, hl⟩ := small_point hy
  exact ⟨y, l, Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hl), Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hl⟩

end Slice
