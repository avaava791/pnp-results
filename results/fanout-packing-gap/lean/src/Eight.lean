module
public import Prefix
@[expose] public section
namespace Eight
abbrev R := Fin 8 → Nat
def vec (a b c d e f g h : Nat) (i : Fin 8) :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

def perm (u : R) := (∀ i, u i < 8) ∧ (∀ i j, u i = u j → i = j)
def base (i : Fin 8) := if i.val < 6 then 5 else 0
def group {α : Type} (x y z : α) (i : Fin 8) := if i.val < 3 then x else if i.val < 6 then y else z
def good (u s t : R) (i : Fin 8) (f : Nat) :=
  base i + (if u i < f then 0 else f) + s i ≤ 6 + t i

def Fit (x y z : Fin 9) := ∃ u s t : R, perm u ∧ perm s ∧ perm t ∧
  ∀ i, good u s t i (group x y z i).val

abbrev InBox (a b c : List Nat) (x y z : Fin 9) :=
  x.val ∈ a ∧ y.val ∈ b ∧ z.val ∈ c

theorem accept (a b c : List Nat) (x y z : Fin 9) (hx : InBox a b c x y z)
    (u s t : R) (hp : perm u ∧ perm s ∧ perm t)
    (cost : ∀ i, ∀ f : Fin 9, f.val ∈ group a b c i → good u s t i f.val) : Fit x y z := by
  refine ⟨u,s,t,hp.1,hp.2.1,hp.2.2,fun i => cost i (group x y z i) ?_⟩
  unfold group
  split
  · exact hx.1
  split
  · exact hx.2.1
  exact hx.2.2

theorem pick0 (x y z : Fin 9) (h : (InBox [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 8] [0, 1, 2, 3, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 3 6 7 4 5) (vec 2 6 7 5 0 1 3 4) (vec 1 5 6 7 3 4 0 2) (by unfold perm; decide) (by unfold good; decide)
theorem pick1 (x y z : Fin 9) (h : (InBox [0, 1, 2, 7, 8] [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 4, 5, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 4 5 6 0 1 2 3 7) (vec 0 1 2 5 6 7 4 3) (vec 1 2 3 4 5 6 0 7) (by unfold perm; decide) (by unfold good; decide)
theorem pick2 (x y z : Fin 9) (h : (InBox [0, 3, 4, 5, 6, 7, 8] [0, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 3 4 5 6 7) (vec 1 2 3 4 6 0 5 7) (vec 0 1 2 3 5 4 7 6) (by unfold perm; decide) (by unfold good; decide)
theorem pick3 (x y z : Fin 9) (h : (InBox [0, 1, 2, 3, 5, 6, 7, 8] [0, 1, 2, 3, 8] [0, 4, 5, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 4 5 6 7 2 3) (vec 7 4 0 1 2 3 5 6) (vec 6 7 2 3 4 5 1 0) (by unfold perm; decide) (by unfold good; decide)
theorem pick4 (x y z : Fin 9) (h : (InBox [0, 1, 2, 3, 8] [0, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 5 6 7 2 3 4 0 1) (vec 0 1 2 6 7 3 4 5) (vec 2 3 4 5 6 7 1 0) (by unfold perm; decide) (by unfold good; decide)
theorem pick5 (x y z : Fin 9) (h : (InBox [0, 1, 2, 3, 4, 5, 8] [0, 4, 5, 6, 7, 8] [0, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 6 7 1 2 3 4 5) (vec 2 0 1 3 4 7 5 6) (vec 1 4 5 2 3 6 7 0) (by unfold perm; decide) (by unfold good; decide)
theorem pick6 (x y z : Fin 9) (h : (InBox [0, 1, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 3 4 5 0 1 2 6 7) (vec 0 1 2 4 3 5 6 7) (vec 0 1 2 3 7 6 5 4) (by unfold perm; decide) (by unfold good; decide)
theorem pick7 (x y z : Fin 9) (h : (InBox [0, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 8] [0, 1, 2, 5, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 5 6 7 3 4) (vec 6 7 5 0 1 2 3 4) (vec 5 6 7 2 3 4 1 0) (by unfold perm; decide) (by unfold good; decide)
theorem pick8 (x y z : Fin 9) (h : (InBox [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 4, 6, 7, 8] [0, 1, 2, 3, 4, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 3 4 5 6 7) (vec 1 5 7 6 0 2 3 4) (vec 0 4 6 7 3 5 1 2) (by unfold perm; decide) (by unfold good; decide)
theorem pick9 (x y z : Fin 9) (h : (InBox [0, 1, 2, 6, 7, 8] [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 3 4 5 0 1 2 6 7) (vec 0 1 2 5 6 7 3 4) (vec 1 2 3 4 5 6 0 7) (by unfold perm; decide) (by unfold good; decide)
theorem pick10 (x y z : Fin 9) (h : (InBox [0, 3, 4, 5, 6, 7, 8] [0, 4, 8] [0, 1, 2, 5, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 3 6 7 4 5) (vec 2 3 6 7 0 1 4 5) (vec 1 2 5 6 3 4 0 7) (by unfold perm; decide) (by unfold good; decide)
theorem pick11 (x y z : Fin 9) (h : (InBox [0, 1, 2, 5, 6, 7, 8] [0, 1, 2, 8] [0, 3, 4, 5, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 3 4 5 6 7 1 2) (vec 7 0 1 2 3 4 5 6) (vec 6 1 2 3 4 5 7 0) (by unfold perm; decide) (by unfold good; decide)
theorem pick12 (x y z : Fin 9) (h : (InBox [0, 3, 4, 5, 6, 7, 8] [0, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 3 4 5 6 7) (vec 3 4 5 6 2 7 0 1) (vec 2 3 4 5 7 6 0 1) (by unfold perm; decide) (by unfold good; decide)
theorem pick13 (x y z : Fin 9) (h : (InBox [0, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 7, 8] [0, 1, 2, 4, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 4 5 6 3 7) (vec 6 7 5 0 1 2 4 3) (vec 5 6 7 2 3 4 0 1) (by unfold perm; decide) (by unfold good; decide)
theorem pick14 (x y z : Fin 9) (h : (InBox [0, 3, 4, 5, 6, 7, 8] [0, 4, 5, 8] [0, 6, 7, 8] x y z)) : Fit x y z := by
  exact accept _ _ _ x y z h (vec 0 1 2 3 6 7 4 5) (vec 2 3 4 7 0 1 5 6) (vec 1 2 3 6 4 5 7 0) (by unfold perm; decide) (by unfold good; decide)
def test (x y z : Fin 9) := decide (InBox [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 8] [0, 1, 2, 3, 6, 7, 8] x y z) || (decide (InBox [0, 1, 2, 7, 8] [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 4, 5, 6, 7, 8] x y z) || (decide (InBox [0, 3, 4, 5, 6, 7, 8] [0, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 8] x y z) || (decide (InBox [0, 1, 2, 3, 5, 6, 7, 8] [0, 1, 2, 3, 8] [0, 4, 5, 6, 7, 8] x y z) || (decide (InBox [0, 1, 2, 3, 8] [0, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 7, 8] x y z) || (decide (InBox [0, 1, 2, 3, 4, 5, 8] [0, 4, 5, 6, 7, 8] [0, 6, 7, 8] x y z) || (decide (InBox [0, 1, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 8] x y z) || (decide (InBox [0, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 8] [0, 1, 2, 5, 6, 7, 8] x y z) || (decide (InBox [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 4, 6, 7, 8] [0, 1, 2, 3, 4, 8] x y z) || (decide (InBox [0, 1, 2, 6, 7, 8] [0, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 7, 8] x y z) || (decide (InBox [0, 3, 4, 5, 6, 7, 8] [0, 4, 8] [0, 1, 2, 5, 6, 7, 8] x y z) || (decide (InBox [0, 1, 2, 5, 6, 7, 8] [0, 1, 2, 8] [0, 3, 4, 5, 6, 7, 8] x y z) || (decide (InBox [0, 3, 4, 5, 6, 7, 8] [0, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 8] x y z) || (decide (InBox [0, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 7, 8] [0, 1, 2, 4, 8] x y z) || (decide (InBox [0, 3, 4, 5, 6, 7, 8] [0, 4, 5, 8] [0, 6, 7, 8] x y z)))))))))))))))
theorem cover0 : ∀ y z, test 0 y z = true := by decide
theorem cover1 : ∀ y z, test 1 y z = true := by decide
theorem cover2 : ∀ y z, test 2 y z = true := by decide
theorem cover3 : ∀ y z, test 3 y z = true := by decide
theorem cover4 : ∀ y z, test 4 y z = true := by decide
theorem cover5 : ∀ y z, test 5 y z = true := by decide
theorem cover6 : ∀ y z, test 6 y z = true := by decide
theorem cover7 : ∀ y z, test 7 y z = true := by decide
theorem cover8 : ∀ y z, test 8 y z = true := by decide
theorem fits (x y z : Fin 9) : Fit x y z := by
  have h : test x y z = true := by
    have xs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 := by omega
    rcases xs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cover0 y z
    · exact cover1 y z
    · exact cover2 y z
    · exact cover3 y z
    · exact cover4 y z
    · exact cover5 y z
    · exact cover6 y z
    · exact cover7 y z
    · exact cover8 y z
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact pick0 x y z h
  · exact pick1 x y z h
  · exact pick2 x y z h
  · exact pick3 x y z h
  · exact pick4 x y z h
  · exact pick5 x y z h
  · exact pick6 x y z h
  · exact pick7 x y z h
  · exact pick8 x y z h
  · exact pick9 x y z h
  · exact pick10 x y z h
  · exact pick11 x y z h
  · exact pick12 x y z h
  · exact pick13 x y z h
  · exact pick14 x y z h
#print axioms fits
end Eight
