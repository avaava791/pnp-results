import Slice.Cube

namespace Slice.Block
open scoped Classical
variable {d r : Nat}

structure Sub (P : Word d → Prop) : Prop where
  z : P (zero d)
  add : ∀ {x y}, P x → P y → P (xorWord x y)

structure Lin (h : Word d → Word r) : Prop where
  z : h (zero d) = zero r
  add : ∀ x y, h (xorWord x y) = xorWord (h x) (h y)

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

theorem sub_translate {A : Word d → Prop} (ha : Sub A) {u : Word d} (hu : A u)
    (x : Word d) : A (xorWord x u) ↔ A x :=
  ⟨fun hx => by simpa only [cancel] using ha.add hx hu, fun hx => ha.add hx hu⟩

/-- Each nonempty fiber of the map from A to cosets of P is a translate
    of the fiber at zero. Count pairs (y,x) with x in A and y + h x in P. -/
theorem restricted_grow_count {A : Word d → Prop} {P : Word r → Prop}
    {h : Word d → Word r} (ha : Sub A) (hp : Sub P) (hh : Lin h) :
    sizeOfSet (fun y => ∃ x, A x ∧ P (xorWord y (h x))) *
      sizeOfSet (fun x => A x ∧ P (h x)) = sizeOfSet P * sizeOfSet A := by
  let g := fun y x => mark (A x ∧ P (xorWord y (h x)))
  have row (y : Word r) : total (g y) =
      sizeOfSet (fun x => A x ∧ P (h x)) * mark (∃ x, A x ∧ P (xorWord y (h x))) := by
    by_cases he : ∃ x, A x ∧ P (xorWord y (h x))
    · rw [show mark (∃ x, A x ∧ P (xorWord y (h x))) = 1 by simp [mark,he],
        Nat.mul_one]
      obtain ⟨u,hu,hp'⟩ := he
      rw [← shift_sum u (g y)]
      unfold sizeOfSet
      apply congrArg total
      funext x
      have hs : xorWord y (h (xorWord x u)) = xorWord (h x) (xorWord y (h u)) := by
        rw [hh.add, ← assoc, comm y (h x), assoc]
      simp only [g,mark,hs,sub_translate ha hu,sub_translate hp hp']
      split <;> rfl
    · have hn (x : Word d) : ¬(A x ∧ P (xorWord y (h x))) := fun hx => he ⟨x,hx⟩
      simp [g,mark,hn,total_const]
  have col (x : Word d) : total (fun y => g y x) = sizeOfSet P * mark (A x) := by
    by_cases hx : A x
    · simpa [g,mark,hx,sizeOfSet] using shift_sum (h x) (fun y => mark (P y))
    · simp [g,mark,hx,total_const]
  have he := total_swap g
  simp only [row,col,total_scale] at he
  rw [Nat.mul_comm]
  exact he

theorem sub_size {P : Word d → Prop} (hp : Sub P) :
    ∃ i, i ≤ d ∧ sizeOfSet P = 2^i := by
  induction d with
  | zero =>
    have h : P .nil := hp.z
    exact ⟨0, Nat.le_refl _, by simp [sizeOfSet,total,mark,h]⟩
  | succ n ih =>
    let B (b : Bool) (w : Word n) := P (.cons b w)
    have hs : Sub (B false) := ⟨hp.z,fun hx hy => hp.add hx hy⟩
    obtain ⟨i,hi,he⟩ := ih hs
    have hc : Closed3 P := fun _ _ _ hx hy hz => hp.add hx (hp.add hy hz)
    have splitP : sizeOfSet P = sizeOfSet (B false) + sizeOfSet (B true) := rfl
    rw [splitP]
    by_cases hb : ∃ w, B true w
    · have h₁ : sizeOfSet (B false) ≤ sizeOfSet (B true) := fiber_le P hc false hb
      have h₂ : sizeOfSet (B true) ≤ sizeOfSet (B false) :=
        fiber_le P hc true ⟨_,hp.z⟩
      exact ⟨i+1,Nat.succ_le_succ hi,by rw [Nat.le_antisymm h₂ h₁,he,Nat.pow_succ,Nat.mul_two]⟩
    · exact ⟨i, Nat.le_succ_of_le hi, by rw [empty_mass _ hb, Nat.add_zero,he]⟩

end Slice.Block
