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

theorem small_point {f : Word n → Nat} {m : Nat} (h : total f < 2^n * m) :
    ∃ w, f w < m := by
  apply Classical.byContradiction
  intro hn
  have h' : ∀ w, m ≤ f w := fun w => Nat.le_of_not_lt (fun hw => hn ⟨w,hw⟩)
  have he := total_mono h'
  rw [total_const] at he
  omega

def dist : {m : Nat} → Word m → Word m → Nat
  | 0, _, _ => 0
  | _+1, .cons b x, .cons c y => if b = c then dist x y else dist x y + 1

theorem dist_le (x y : Word n) : dist x y ≤ n := by
  induction x with
  | nil => cases y; exact Nat.le_refl _
  | cons b x ih =>
    cases y with
    | cons c y => have := ih y; simp only [dist]; split <;> omega

/-- Pascal recursion for the size of the closed Hamming ball. -/
def volume : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => volume n 0
  | n+1, r+1 => volume n (r+1) + volume n r

def mark (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem ball_total (x : Word n) (r : Nat) :
    total (fun y => mark (dist x y ≤ r)) = volume n r := by
  induction x generalizing r with
  | nil => simp [total, dist, mark, volume]
  | cons b x ih =>
    cases b <;> cases r <;>
      simp only [total, dist, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Nat.succ_le_succ_iff, ih, volume] <;>
      simp [mark, total_const, Nat.add_comm]

/-- Number of bits for a rank, zero for volumes zero and one. -/
def bits (v : Nat) : Nat := if v ≤ 1 then 0 else (v-1).log2 + 1

theorem bits_le (v k : Nat) : bits v ≤ k ↔ v ≤ 2^k := by
  unfold bits
  split
  · have := Nat.two_pow_pos k; omega
  · have hp : v - 1 ≠ 0 := by omega
    rw [Nat.succ_le_iff, Nat.log2_lt hp]
    omega

/-- Count points with small cumulative rank, including all ties. -/
theorem small_ranks (x : Word n) (c r : Nat) :
    total (fun y => mark (dist x y ≤ r ∧ volume n (dist x y) ≤ c)) ≤ c := by
  induction r with
  | zero =>
    by_cases h : volume n 0 ≤ c
    · rw [← ball_total x] at h
      apply Nat.le_trans _ h
      apply total_mono
      intro y
      simp only [mark]; split <;> split <;> omega
    · have he : ∀ y, mark (dist x y ≤ 0 ∧ volume n (dist x y) ≤ c) = 0 := by
        intro y
        simp only [mark]; split
        · rename_i hp
          exact False.elim (h (by rw [Nat.eq_zero_of_le_zero hp.1] at hp; exact hp.2))
        · rfl
      simp only [he, total_const, Nat.mul_zero, Nat.zero_le]
  | succ r ih =>
    by_cases h : volume n (r+1) ≤ c
    · rw [← ball_total x] at h
      apply Nat.le_trans _ h
      apply total_mono
      intro y
      simp only [mark]; split <;> split <;> omega
    · apply Nat.le_trans _ ih
      apply total_mono
      intro y
      simp only [mark]; split
      · rename_i hp
        have hne : dist x y ≠ r + 1 := by
          intro he; rw [he] at hp; exact h hp.2
        rw [ite_eq_left (And.intro (show dist x y ≤ r by omega) hp.2)]
        exact Nat.le_refl _
      · exact Nat.zero_le _

theorem small_volume_bits (x : Word n) (k : Nat) :
    total (fun y => mark (bits (volume n (dist x y)) ≤ k)) ≤ 2^k := by
  simpa only [dist_le, true_and, bits_le] using small_ranks x (2^k) n

theorem leaf_mass (x : Word n) (k : Nat) :
    total (fun y => k - bits (volume n (dist x y))) < 2^k := by
  induction k with
  | zero => simp [total_const]
  | succ k ih =>
    have step (u : Nat) : k + 1 - u = (k-u) + mark (u ≤ k) := by
      unfold mark; split <;> omega
    simp only [step, total_add, Nat.pow_succ]
    have := small_volume_bits x k
    omega

end Slice
