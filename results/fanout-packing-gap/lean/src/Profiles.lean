module
public import Full
@[expose] public section

namespace Profile
open LocalTree

/-- A mask requests truth on its active rows. Disjointness also applies to
    inactive rows, where no truth value is prescribed. -/
def Able (t : Tree) {p : Nat} (v : Fin p → Tree.Reading) (a : Fin p → Bool) : Prop :=
  ∃ x : Fin p → t.Input, (∀ i j, i ≠ j → t.disj (x i) (x j)) ∧
    ∀ i, a i = true → t.holds (v i) (x i)

variable {p : Nat}

theorem leaf_iff (v : Fin p → Tree.Reading) (a : Fin p → Bool) :
    Able .leaf v a ↔ ∀ i j, a i = true → a j = true → i = j := by
  constructor
  · rintro ⟨x,d,h⟩ i j hi hj
    by_contra ne
    exact d i j ne ⟨h i hi,h j hj⟩
  · intro one
    exact ⟨a,fun i j ne hh => ne (one i j hh.1 hh.2),fun _ hi => hi⟩

theorem tap_iff (k : Nat) (v : Fin p → Tree.Reading) (a : Fin p → Bool) :
    Able (.tap k) v a ↔ ∀ i, a i = true → v i k = true := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h
  · exact fun h => ⟨fun _ => (),fun _ _ _ => True.intro,h⟩

theorem both_iff (l r : Tree) (v : Fin p → Tree.Reading) (a : Fin p → Bool) :
    Able (.both l r) v a ↔ Able l v a ∧ Able r v a := by
  constructor
  · rintro ⟨x,d,h⟩
    exact ⟨⟨fun i => (x i).1,fun i j ne => (d i j ne).1,fun i hi => (h i hi).1⟩,
           ⟨fun i => (x i).2,fun i j ne => (d i j ne).2,fun i hi => (h i hi).2⟩⟩
  · rintro ⟨⟨x,dx,hx⟩,⟨y,dy,hy⟩⟩
    exact ⟨fun i => (x i,y i),fun i j ne => ⟨dx i j ne,dy i j ne⟩,
           fun i hi => ⟨hx i hi,hy i hi⟩⟩

/-- Compute the branch selector directly from the left input. -/
def holdsDec (t : Tree) (v : Tree.Reading) (x : t.Input) : Decidable (t.holds v x) := by
  cases t with
  | leaf => exact decEq (α := Bool) x true
  | tap k => exact decEq (v k) true
  | both l r =>
    change Decidable (l.holds v x.1 ∧ r.holds v x.2)
    letI := holdsDec l v x.1
    letI := holdsDec r v x.2
    infer_instance
  | either l r =>
    change Decidable (l.holds v x.1 ∨ r.holds v x.2)
    letI := holdsDec l v x.1
    letI := holdsDec r v x.2
    infer_instance

theorem either_iff (l r : Tree) (v : Fin p → Tree.Reading) (a : Fin p → Bool) :
    Able (.either l r) v a ↔ ∃ b : Fin p → Bool,
      Able l v (fun i => a i && b i) ∧ Able r v (fun i => a i && !(b i)) := by
  constructor
  · rintro ⟨x,d,h⟩
    let b := fun i => @decide _ (holdsDec l (v i) (x i).1)
    have test (i) : b i = true ↔ l.holds (v i) (x i).1 :=
      @decide_eq_true_iff _ (holdsDec l (v i) (x i).1)
    refine ⟨b,⟨fun i => (x i).1,fun i j ne => (d i j ne).1,?_⟩,
              ⟨fun i => (x i).2,fun i j ne => (d i j ne).2,?_⟩⟩
    · intro i hi
      exact (test i).mp (Bool.and_eq_true_iff.mp hi).2
    · intro i hi
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hi
      exact Or.resolve_left (h i ha) (fun hl => by simp [(test i).mpr hl] at hb)
  · rintro ⟨b,⟨x,dx,hx⟩,⟨y,dy,hy⟩⟩
    refine ⟨fun i => (x i,y i),fun i j ne => ⟨dx i j ne,dy i j ne⟩,?_⟩
    intro i hi
    cases hb : b i with
    | true => exact Or.inl (hx i (by simp [hi,hb]))
    | false => exact Or.inr (hy i (by simp [hi,hb]))

end Profile

#print axioms Profile.leaf_iff
#print axioms Profile.tap_iff
#print axioms Profile.both_iff
#print axioms Profile.holdsDec
#print axioms Profile.either_iff
