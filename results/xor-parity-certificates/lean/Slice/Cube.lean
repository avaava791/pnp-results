import Std

/- A Boolean cube with a direct sum over all of its points. -/
namespace Slice

inductive Word : Nat → Type
  | nil : Word 0
  | cons {n : Nat} (b : Bool) (w : Word n) : Word (n+1)

variable {n : Nat}

def total : {m : Nat} → (Word m → Nat) → Nat
  | 0, f => f .nil
  | _+1, f => total (fun w => f (.cons false w)) + total (fun w => f (.cons true w))

theorem total_add (f g : Word n → Nat) :
    total (fun w => f w + g w) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem total_mono {f g : Word n → Nat} (h : ∀ w, f w ≤ g w) :
    total f ≤ total g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih (fun w => h (.cons false w))) (ih (fun w => h (.cons true w)))

theorem total_const (c : Nat) : total (fun _ : Word n => c) = 2^n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

def mark (p : Prop) [Decidable p] : Nat := if p then 1 else 0

open scoped Classical
variable {d : Nat}

theorem total_swap {m : Nat} (g : Word n → Word m → Nat) :
    total (fun x => total (g x)) = total (fun y => total (fun x => g x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih, total_add]

theorem total_scale (f : Word n → Nat) (s : Nat) :
    total (fun x => s * f x) = s * total f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Nat.mul_add]

def zero : (s : Nat) → Word s
  | 0 => .nil
  | s+1 => .cons false (zero s)

theorem singleton (x : Word n) : total (fun y => mark (x = y)) = 1 := by
  induction x with
  | nil => simp [total, mark]
  | cons b x ih =>
    have hz : mark False = 0 := rfl
    cases b <;>
      simp only [total, Word.cons.injEq, Bool.true_eq_false, Bool.false_eq_true,
        true_and, false_and, hz, total_const, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
        ih]

def xorWord : {k : Nat} → Word k → Word k → Word k
  | 0, _, _ => .nil
  | _+1, .cons a x, .cons b y => .cons (a ^^ b) (xorWord x y)

theorem xor_zero (x y : Word d) : xorWord x y = zero d ↔ x = y := by
  induction x with
  | nil => cases y; simp [xorWord, zero]
  | cons a x ih =>
    cases y with
    | cons b y => cases a <;> cases b <;> simp [zero, xorWord, ih]

def Closed3 (A : Word d → Prop) : Prop :=
  ∀ x y z, A x → A y → A z → A (xorWord x (xorWord y z))

theorem shift_sum (w : Word d) (f : Word d → Nat) :
    total (fun v => f (xorWord v w)) = total f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [total, xorWord, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, ih (fun x => f (.cons true x)), ih (fun x => f (.cons false x))] <;>
      first | rfl | exact Nat.add_comm _ _

noncomputable def sizeOfSet (A : Word d → Prop) := total (fun v => mark (A v))

theorem empty_mass (A : Word d → Prop) (h : ¬∃ v, A v) : sizeOfSet A = 0 := by
  have hn (v : Word d) : ¬ A v := fun hv => h ⟨v,hv⟩
  unfold sizeOfSet
  simp [mark, hn, total_const]

theorem fiber_le (A : Word (d+1) → Prop) (h : Closed3 A) (g : Bool)
    (hg : ∃ v, A (.cons (!g) v)) :
    sizeOfSet (fun v => A (.cons g v)) ≤ sizeOfSet (fun v => A (.cons (!g) v)) := by
  by_cases ex : ∃ v, A (.cons g v)
  · obtain ⟨y,hy⟩ := ex
    obtain ⟨z,hz⟩ := hg
    unfold sizeOfSet
    rw [← shift_sum (xorWord y z) (fun v => mark (A (.cons (!g) v)))]
    apply total_mono
    intro v
    have h1 : A (.cons g v) → A (.cons (!g) (xorWord v (xorWord y z))) := by
      intro hv
      have := h _ _ _ hv hy hz
      cases g <;> simpa [xorWord] using this
    unfold mark
    split
    · rename_i hx; rw [ite_eq_left (h1 hx)]; exact Nat.le_refl _
    · exact Nat.zero_le _
  · rw [empty_mass _ ex]; exact Nat.zero_le _

end Slice
