import Achieve

/- A local input is represented by the 4-bit mask of messages passing it.
Lists retain repeated masks as distinct row positions. -/
namespace Four
open List

def pass (x c : Nat) := (x &&& c) != 0
def cols : List Nat := [1,2,4,8]
def Valid (xs : List Nat) : Prop := (∀ x ∈ xs, x < 16) ∧ Sharing.Hard pass xs cols

def pad (n : Nat) (xs : List Nat) := xs ++ replicate (n - xs.length) 15

def base : Nat → List Nat
  | 0 => [0]
  | 8 => [3,5,9,14]
  | 9 => [3,6,10,13]
  | 10 => [5,6,12,11]
  | 11 => [9,10,12,7]
  | i => [i,15-i]

def allowed (n : Nat) := if n < 4 then 8 else 12

def leRows : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => ((x &&& y) == x) && leRows xs ys
  | _, _ => false

def raw : List (List Nat × Nat) :=
  [([0],0),
   ([1,2],1),
   ([1,4],1),
   ([1,6],1),
   ([1,8],1),
   ([1,10],1),
   ([1,12],1),
   ([1,14],1),
   ([2,4],2),
   ([2,5],2),
   ([2,8],2),
   ([2,9],2),
   ([2,12],2),
   ([2,13],2),
   ([3,4],3),
   ([3,8],3),
   ([3,12],3),
   ([4,8],4),
   ([4,9],4),
   ([4,10],4),
   ([4,11],4),
   ([5,8],5),
   ([5,10],5),
   ([6,8],6),
   ([6,9],6),
   ([7,8],7),
   ([3,5,9,14],8),
   ([3,6,10,13],9),
   ([5,6,12,11],10),
   ([9,10,12,7],11)]

theorem raw_sound :
    ∀ a ∈ raw, a.1.Nodup ∧ a.2 < 12 ∧ (a.2 ≥ 8 → a.1.length = 4) ∧
      (base a.2).length = a.1.length ∧ leRows a.1 (base a.2) = true := by
  decide +kernel

def small (t : List Nat) : List Nat :=
  (range 16).filter fun x => decide (2*(t.filter (pass x)).length ≤ t.length)

theorem witness {xs : List Nat} (h : Valid xs) (t : List Nat) (ht : t.Sublist cols)
    (ne : 0 < t.length) : ∃ x ∈ small t, x ∈ xs := by
  obtain ⟨x,hx,hf⟩ := h.2 t ht ne
  exact ⟨x,mem_filter.mpr ⟨mem_range.mpr (h.1 x hx),decide_eq_true hf⟩,hx⟩

theorem mem_split {α : Type} {x : α} {xs : List α} {p : α → Prop} :
    (∃ y ∈ x :: xs, p y) ↔ p x ∨ ∃ y ∈ xs, p y := by simp

theorem mem_empty {α : Type} {p : α → Prop} : (∃ y ∈ ([] : List α), p y) ↔ False := by simp

/- Eight obstruction tests (the singletons and triples) suffice to
extract one of the listed irreducible patterns or a dominated pair. -/
set_option maxHeartbeats 3200000 in
theorem classify {xs : List Nat} (h : Valid xs) :
    ∃ a ∈ raw, a.1 ⊆ xs := by
  have h0 : ∃ x ∈ [0,2,4,6,8,10,12,14], x ∈ xs := witness h [1] (by decide) (by decide)
  have h1 : ∃ x ∈ [0,1,4,5,8,9,12,13], x ∈ xs := witness h [2] (by decide) (by decide)
  have h2 : ∃ x ∈ [0,1,2,3,8,9,10,11], x ∈ xs := witness h [4] (by decide) (by decide)
  have h3 : ∃ x ∈ [0,1,2,3,4,5,6,7], x ∈ xs := witness h [8] (by decide) (by decide)
  have h4 : ∃ x ∈ [0,1,2,3,4,5,8,9], x ∈ xs := witness h [2,4,8] (by decide) (by decide)
  have h5 : ∃ x ∈ [0,1,2,3,4,6,8,10], x ∈ xs := witness h [1,4,8] (by decide) (by decide)
  have h6 : ∃ x ∈ [0,1,2,4,5,6,8,12], x ∈ xs := witness h [1,2,8] (by decide) (by decide)
  have h7 : ∃ x ∈ [0,1,2,4,8,9,10,12], x ∈ xs := witness h [1,2,4] (by decide) (by decide)
  simp only [raw,mem_split,mem_empty,or_false,
    cons_subset,nil_subset,and_true] at *
  clear h
  by_cases z : 0 ∈ xs
  · exact Or.inl z
  by_cases a : 1 ∈ xs
  · clear h1 h2 h3 h4 h5 h6 h7
    grind only
  by_cases b : 2 ∈ xs
  · clear h0 h2 h3 h4 h5 h6 h7
    grind only
  by_cases c : 4 ∈ xs
  · clear h0 h1 h3 h4 h5 h6 h7
    grind only
  by_cases d : 8 ∈ xs
  · clear h0 h1 h2 h4 h5 h6 h7
    grind only
  simp only [z,a,b,c,d,false_or,false_and,and_false] at *
  grind (splits := 32) only

end Four

