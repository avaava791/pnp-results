import DeltaBaseSix
import DeltaEight
import DeltaCubic

/- Full two-omission lower bound, exact core size, and the strict
   square-root estimate. All quantifiers over budgets are effective. -/
namespace DeltaSquare
open List HalfFamily Cone TailMin MaxAffine

theorem exact_all (t : Nat) : DeltaFinite.Exact t :=
  DeltaAll.exact_all DeltaBase.six DeltaEight.lower t

theorem pair (n : Nat) (pos : 2 ≤ n) : DeltaSharp.PairAt n := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2,by omega⟩
  exact DeltaFinite.place t (exact_all t)

theorem full : DeltaSharp.PairBound := fun n h => pair n (by omega)

theorem exact_Q (n : Nat) (pos : 2 ≤ n) :
    solo (3*n) (DeltaCore.Q n) + 1 = 4*n := by
  obtain ⟨valid,len⟩ := DeltaCore.init n
  exact Nat.le_antisymm (DeltaCore.upper (by omega))
    (pair n pos _ valid (by omega) _ (DeltaCore.self n _))

theorem progression (n m : Nat) (big : 3 ≤ n) (pos : 1 ≤ m) :
    (n-1)*m ≤ rate (n*m+3*n-1) :=
  DeltaSharp.progression full n m big pos

theorem shifted (H : Nat) : (H-rate H+2)^2 < 12*(H+1) :=
  DeltaInduct.shifted_from_eight (exact_all 6) H

theorem square (H : Nat) (pos : 1 ≤ H) : (H-rate H)^2 < 12*H :=
  DeltaInduct.square_from_eight (exact_all 6) H pos

theorem modulus (k H : Nat) (pos : 1 ≤ H) (large : 12*k^2 ≤ H) :
    rate H ≤ H ∧ k*(H-rate H) < H := by
  refine ⟨(coefficients H pos).2.2.1,?_⟩
  by_cases e : k = 0
  · subst k; simp only [Nat.zero_mul]; exact pos
  have a := Nat.mul_lt_mul_of_pos_left (square H pos) (Nat.pow_pos (n:=2) (by omega : 0 < k))
  rw [← Nat.mul_pow,← Nat.mul_assoc,Nat.mul_comm (k^2)] at a
  have p := Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right H large)
  rw [← Nat.pow_two] at p
  exact Nat.lt_of_not_ge fun h => Nat.not_le_of_lt p (Nat.pow_le_pow_left h 2)

theorem witness (H : Nat) (pos : 1 ≤ H) :
    ∃ q : Bits → Bool, solo (H+1) q = H ∧
      ∀ E, solo (H+1) E < H → (H-fee (H+1) E q+2)^2 < 12*(H+1) := by
  obtain ⟨q,size,all⟩ := (LimitRate.minimax pos).2
  exact ⟨q,size,fun E h => Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le_sub_left (all E h) H) 2) 2)
    (shifted H)⟩

theorem circuits (H : Nat) (pos : 1 ≤ H) :
    ∃ C : Circuit, C.gates.length = H ∧
      (∀ A : Circuit, A.gates.length < H →
        ∃ x : List Bool, x.length = H+1 ∧ eval A x [] ≠ eval C x []) ∧
      (∀ E B : Circuit, E.gates.length < H → 12*(H+1) ≤ (H-B.gates.length+2)^2 →
        ∃ x : List Bool, x.length = H+1 ∧ eval B x [eval E x []] ≠ eval C x []) := by
  obtain ⟨q,size,all⟩ := witness H pos
  obtain ⟨C,l,ok⟩ := solo_optimal (H+1) q
  refine ⟨C,l.trans size,?_,?_⟩
  · intro A small
    apply Classical.byContradiction
    intro no
    have le : solo (H+1) q ≤ A.gates.length := by
      apply solo_le (D:=A)
      intro x hx
      rw [← ok x hx]
      exact Classical.byContradiction fun ne => no ⟨x,(cube_mem _ _).mp hx,ne⟩
    omega
  · intro E B small gain
    apply Classical.byContradiction
    intro no
    let e := fun x => eval E x []
    have bound : fee (H+1) e q ≤ B.gates.length := by
      refine TailMin.iff_le.mp ⟨B,Nat.le_refl _,?_⟩
      intro x hx
      rw [← ok x hx]
      exact Classical.byContradiction fun ne => no ⟨x,(cube_mem _ _).mp hx,ne⟩
    have le : solo (H+1) e ≤ E.gates.length := solo_le (D:=E) (fun _ _ => rfl)
    exact Nat.not_le_of_lt (all e (Nat.lt_of_le_of_lt le small))
      (Nat.le_trans gain (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.sub_le_sub_left bound H) 2) 2))

/-- The improved relative error is uniform over the number of outputs. -/
theorem uniform (k H : Nat) (pos : 1 ≤ H) (large : 12*k^2 ≤ H) (j : Nat) (many : 2 ≤ j) :
    Maximum.maximum H j ≤ (j-1)*H ∧
      k*((j-1)*H-Maximum.maximum H j) < (j-1)*H := by
  obtain ⟨_,good⟩ := modulus k H pos large
  refine ⟨(DeltaJump.sandwich H j pos many).2,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (DeltaJump.deficit H j pos many))
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left good (by omega)

end DeltaSquare
