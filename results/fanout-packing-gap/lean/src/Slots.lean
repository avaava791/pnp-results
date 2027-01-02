module
public import Two
public import Full
@[expose] public section
namespace Two
namespace Rows
variable (R : Rows)

def X (i : Nat) := decide ((R.n ≤ i ∧ i < R.n+R.x) ∨ R.n+R.x+R.y ≤ i)
def Y (i : Nat) := decide (R.n+R.x ≤ i)
def rX (p i : Nat) :=
  if R.X i then (if i < R.n + R.x then i - R.n else i - R.n - R.y) else p+i
def rY (p i : Nat) := if R.Y i then i - R.n - R.x else p+i
def swap (i : Nat) :=
  if R.n ≤ i ∧ i < R.n+R.x then i+R.y
  else if R.n+R.x ≤ i ∧ i < R.n+R.x+R.y then i-R.x else i

theorem sepX (p : Nat) : Rank.Separate (fun i : Fin p => R.rX p i.val) := by
  intro i j h
  apply Fin.ext
  simp only [rX,X,decide_eq_true_eq] at h
  split_ifs at h <;> omega

theorem sepY (p : Nat) : Rank.Separate (fun i : Fin p => R.rY p i.val) := by
  intro i j h
  apply Fin.ext
  simp only [rY,Y,decide_eq_true_eq] at h
  split_ifs at h <;> omega

theorem sepSwap (p : Nat) : Rank.Separate (fun i : Fin p => R.swap i.val) := by
  intro i j h
  apply Fin.ext
  simp only [swap] at h
  split_ifs at h <;> omega

end Rows
namespace Table
variable (T : Table)

def flagX (i : Fin (T.r+1)) := T.chosen.X i.val
def flagY (i : Fin (T.r+1)) := T.chosen.Y i.val
def py (i : Fin (T.r+1)) := if T.flagX i then T.high else T.c
def rank (i : Fin (T.r+1)) := if T.a ≤ T.b then i.val else T.chosen.swap i.val

theorem assignedX : Rank.Assigned (fun _ => T.a) T.flagX := by
  refine ⟨_,T.chosen.sepX (T.r+1),?_⟩
  intro i hi
  obtain ⟨s,hx,_,_⟩ := T.feasible
  simp only [Rows.rX,flagX,Rows.X,decide_eq_true_eq] at *
  split_ifs <;> omega

theorem assignedY : Rank.Assigned T.py T.flagY := by
  refine ⟨_,T.chosen.sepY (T.r+1),?_⟩
  intro i hi
  obtain ⟨s,_,hy,hc⟩ := T.feasible
  simp only [Rows.rY,flagY,py,flagX,Rows.X,Rows.Y,decide_eq_true_eq] at *
  split_ifs <;> omega

theorem separate : Rank.Separate T.rank := by
  by_cases h : T.a ≤ T.b
  · intro i j e
    exact Fin.ext (by simpa only [rank,ite_eq_left h] using e)
  · intro i j e
    apply T.chosen.sepSwap (T.r+1) i j
    simpa only [rank,ite_eq_right h] using e

theorem in_range (i : Fin (T.r+1)) : T.rank i < T.r+1 := by
  obtain ⟨s,_,_,_⟩ := T.feasible
  unfold rank Rows.swap
  split_ifs <;> omega

theorem offX (i : Fin (T.r+1)) (off : T.flagX i = false) : T.a < T.r+1 := by
  obtain ⟨s,_,_,_⟩ := T.feasible
  have hx := T.lengths.2.2.2.1
  simp only [flagX,Rows.X,decide_eq_false_iff_not] at off
  omega

theorem offY (i : Fin (T.r+1)) (off : T.flagY i = false) :
    T.py i < T.r+1 ∧ (T.flagX i = true → T.b = T.high) := by
  obtain ⟨s,_,_,hc⟩ := T.feasible
  obtain ⟨_,_,_,hx,hy⟩ := T.lengths
  have := T.b_bounds
  simp only [flagY,flagX,py,Rows.X,Rows.Y,decide_eq_true_eq,decide_eq_false_iff_not] at *
  unfold b at *
  split_ifs <;> omega

theorem charge (R : Rows) (i : Nat) :
    (if R.X i then 0 else T.a) + (if R.Y i then 0 else if R.X i then T.b else T.c) =
      T.cost R (if T.a ≤ T.b then i else R.swap i) := by
  simp only [Rows.X,Rows.Y,decide_eq_true_eq,cost,first,hi,lo,Rows.swap]
  by_cases h : T.a ≤ T.b
  · simp only [ite_eq_left h, max_eq_right h,min_eq_left h]
    repeat' first | omega | split
  · simp only [ite_eq_right h,max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h)]
    repeat' first | omega | split

theorem invoice (i : Fin (T.r+1)) :
    (if T.flagX i then 0 else T.a) + (if T.flagY i then 0 else T.py i) + T.rank i ≤ T.value := by
  have h := (T.at_row T.chosen (T.rank i) (T.in_range i)).trans T.upper
  have bill := T.charge T.chosen i.val
  change (if T.flagX i then 0 else T.a) +
    (if T.flagY i then 0 else if T.flagX i then T.b else T.c) = T.cost T.chosen (T.rank i) at bill
  rw [← bill] at h
  unfold py
  cases hy : T.flagY i with
  | true => simpa only [hy,ite_true] using h
  | false =>
    cases hx : T.flagX i with
    | true => simpa only [hy,hx,(T.offY i hy).2 hx] using h
    | false => simpa [hy,hx] using h

#print axioms assignedX
#print axioms assignedY
#print axioms separate
#print axioms in_range
#print axioms offX
#print axioms offY
#print axioms invoice
end Table
end Two
