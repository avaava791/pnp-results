import Slice.BlockBase

namespace Slice.Block
open scoped Classical
variable {d r : Nat}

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

theorem inter_count {A B : Word d → Prop} (ha : Sub A) (hb : Sub B) :
    sizeOfSet A * sizeOfSet B ≤ 2^d * sizeOfSet (fun x => A x ∧ B x) := by
  have hi : Lin (fun x : Word d => x) := ⟨rfl,fun _ _ => rfl⟩
  rw [Nat.mul_comm (sizeOfSet A), ← restricted_grow_count ha hb hi]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (m := total (fun _ : Word d => 1))
  · unfold sizeOfSet
    apply total_mono
    intro y
    unfold mark
    split <;> decide
  · simp [total_const]

theorem grow_count {P : Word r → Prop} {h : Word d → Word r} (hp : Sub P) (hh : Lin h) :
    sizeOfSet (grow P h) * sizeOfSet (fun x => P (h x)) = sizeOfSet P * 2^d := by
  have ht : Sub (fun _ : Word d => True) := ⟨trivial,fun _ _ => trivial⟩
  have hs : sizeOfSet (fun _ : Word d => True) = 2^d := by simp [sizeOfSet,mark,total_const]
  unfold grow
  simpa only [true_and,hs] using restricted_grow_count ht hp hh

end Slice.Block
