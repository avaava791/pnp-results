import Slice.Causal

namespace Slice.Block
open scoped Classical
variable {d r : Nat}

structure Sub (P : Word d → Prop) : Prop where
  z : P (zero d)
  add : ∀ {x y}, P x → P y → P (xorWord x y)

structure Lin (h : Word d → Word r) : Prop where
  z : h (zero d) = zero r
  add : ∀ x y, h (xorWord x y) = xorWord (h x) (h y)

def Diff (f : Word d → Bool) (x y : Word d) : Prop :=
  f (xorWord x y) = (f x ^^ f y ^^ f (zero d))

def Nonlinear (f : Word d → Bool) : Prop := ∃ x y, ¬Diff f x y

def Hard (f : Word d → Bool) (c : Nat) : Prop :=
  ∀ P : Word d → Prop, Sub P → (∀ x, P x → f x = f (zero d)) →
    2^c * sizeOfSet P ≤ 2^d

def grow (P : Word r → Prop) (h : Word d → Word r) (y : Word r) : Prop :=
  ∃ x, P (xorWord y (h x))

@[simp] theorem add0 (x : Word d) : xorWord x (zero d) = x := by
  induction x <;> simp_all [xorWord,zero]

theorem comm (x y : Word d) : xorWord x y = xorWord y x := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih => cases y; simp [xorWord,ih,Bool.xor_comm]

@[simp] theorem zeroAdd (x : Word d) : xorWord (zero d) x = x := by rw [comm,add0]

theorem assoc (x y z : Word d) :
    xorWord (xorWord x y) z = xorWord x (xorWord y z) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons b x ih => cases y; cases z; simp [xorWord,ih]

@[simp] theorem selfAdd (x : Word d) : xorWord x x = zero d := (xor_zero _ _).mpr rfl

@[simp] theorem cancel (x y : Word d) : xorWord (xorWord x y) y = x := by
  rw [assoc,selfAdd,add0]

theorem shuffle (x y z w : Word d) :
    xorWord (xorWord x y) (xorWord z w) = xorWord (xorWord x z) (xorWord y w) := by
  rw [assoc,← assoc y,comm y z,assoc,assoc]

theorem sub_pre {P : Word r → Prop} {h : Word d → Word r} (hp : Sub P) (hh : Lin h) :
    Sub (fun x => P (h x)) := by
  constructor
  · rw [hh.z]; exact hp.z
  · intro x y hx hy
    rw [hh.add]
    exact hp.add hx hy

theorem sub_grow {P : Word r → Prop} {h : Word d → Word r} (hp : Sub P) (hh : Lin h) :
    Sub (grow P h) := by
  constructor
  · exact ⟨zero d, by rw [hh.z,add0]; exact hp.z⟩
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨xorWord a b, by rw [hh.add,shuffle]; exact hp.add ha hb⟩

end Slice.Block
