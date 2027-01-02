module
@[expose] public section

namespace Two

/-- The two switch costs, capped at the number r+1 of rows. -/
structure Table where
  r : Nat
  a : Nat
  c : Nat
  high : Nat
  positive : 1 ≤ r
  acap : a ≤ r+1
  mono : c ≤ high
  ycap : high ≤ r+1

structure Rows where
  n : Nat  -- 00
  x : Nat  -- 10
  y : Nat  -- 01
  w : Nat  -- 11

namespace Table
variable (T : Table)

def b := min T.high (T.a + T.c)
def lo := min T.a T.b
def hi := max T.a T.b
def delta := T.c - (T.b - T.a)
def gain := min ((T.delta + 1) / 2) (T.r + 1 - T.hi)
def ceiling := (T.r + 2) / 3
def value := T.r + T.gain

def Allows (R : Rows) : Prop :=
  R.n + R.x + R.y + R.w = T.r+1 ∧
  R.x + R.w ≤ T.a ∧ R.y + R.w ≤ T.high ∧ R.y ≤ T.c

/-- The singleton block with greater cost goes first. -/
def first (R : Rows) := if T.a ≤ T.b then R.x else R.y

def cost (R : Rows) (i : Nat) : Nat :=
  if i < R.n then T.a + T.c
  else if i < R.n + T.first R then T.hi
  else if i < R.n + R.x + R.y then T.lo
  else 0

def peak (R : Rows) : Nat → Nat
  | 0 => 0
  | i+1 => max (peak R i) (T.cost R i + i)

def score (R : Rows) := T.peak R (T.r+1)

theorem b_bounds : T.c ≤ T.b ∧ T.b ≤ T.high ∧ T.b ≤ T.a + T.c := by
  have := T.mono
  unfold b
  omega

theorem limits : T.hi ≤ T.r+1 ∧ T.delta ≤ T.lo ∧ T.lo ≤ T.hi ∧
    T.hi ≤ T.a + T.c ∧ T.lo + T.hi = T.a + T.b ∧ T.delta + T.b = T.c + T.lo := by
  have := T.b_bounds
  have := T.acap
  have := T.ycap
  unfold hi lo delta
  omega

theorem first_len (R : Rows) : T.first R ≤ R.x + R.y := by
  unfold first
  split <;> omega

theorem descending (R : Rows) {i j : Nat} (le : i ≤ j) :
    T.cost R j ≤ T.cost R i := by
  have := T.limits
  unfold cost
  repeat' first | omega | split

theorem peak_spec (R : Rows) (q n : Nat) :
    T.peak R n ≤ q ↔ ∀ i, i < n → T.cost R i + i ≤ q := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    simp only [peak,Nat.max_le,ih]
    constructor
    · rintro ⟨small,last⟩ i hi
      by_cases eq : i = n
      · exact eq.symm ▸ last
      · exact small i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem at_row (R : Rows) (i : Nat) (hi : i < T.r+1) :
    T.cost R i + i ≤ T.score R :=
  (T.peak_spec R (T.score R) (T.r+1)).mp (Nat.le_refl _) i hi

theorem base (R : Rows) : T.r ≤ T.score R := by
  have := T.at_row R T.r (by omega)
  omega

theorem middle (R : Rows) (ok : T.Allows R) :
    T.r + T.lo ≤ T.score R + R.w := by
  obtain ⟨total,_,_,_⟩ := ok
  have := T.limits
  by_cases hn : R.n + R.x + R.y = 0
  · have := T.base R
    omega
  let i := R.n + R.x + R.y - 1
  have row := T.at_row R i (by unfold i; omega)
  have h : T.lo ≤ T.cost R i := by
    unfold cost i
    split <;> first | omega | split <;> first | omega | split <;> omega
  unfold i at row h
  omega

theorem initial (R : Rows) (ok : T.Allows R) (hn : 0 < R.n) :
    T.a + T.c + R.n ≤ T.score R + 1 := by
  obtain ⟨total,_,_,_⟩ := ok
  have row := T.at_row R (R.n - 1) (by omega)
  rw [cost, ite_eq_left (show R.n-1 < R.n by omega)] at row
  omega

/-- Any histogram, including those not saturated in either coordinate. -/
theorem lower (R : Rows) (ok : T.Allows R) : T.value ≤ T.score R := by
  have mid := T.middle R ok
  have := T.limits
  have byRows : R.y + R.w ≤ T.b := by
    unfold b
    unfold Allows at ok
    omega
  obtain ⟨total,hx,hy,hc⟩ := ok
  unfold value gain
  by_cases hn : 0 < R.n
  · have := T.initial R ⟨total,hx,hy,hc⟩ hn
    omega
  · omega

theorem gain_bounds : T.gain ≤ T.delta ∧ T.hi + T.gain ≤ T.r+1 ∧
    (T.hi + T.gain < T.r+1 → T.delta ≤ 2 * T.gain) := by
  have := T.limits
  unfold gain
  omega

def chosen : Rows :=
  ⟨T.r+1-T.hi-T.gain, T.a-T.lo+T.gain, T.b-T.lo+T.gain, T.lo-T.gain⟩

theorem lengths :
    T.chosen.n + T.hi + T.gain = T.r+1 ∧
    T.chosen.n + T.first T.chosen + T.hi = T.r+1 ∧
    T.chosen.n + T.chosen.x + T.chosen.y + T.lo = T.r+1+T.gain ∧
    T.chosen.x + T.chosen.w = T.a ∧ T.chosen.y + T.chosen.w = T.b := by
  have := T.gain_bounds
  have := T.limits
  have : T.lo = min T.a T.b := rfl
  unfold first chosen
  dsimp only
  split <;> omega

theorem feasible : T.Allows T.chosen := by
  have := T.limits
  have := T.b_bounds
  have := T.gain_bounds
  obtain ⟨_,_,len,hx,hy⟩ := T.lengths
  have hw : T.chosen.w = T.lo - T.gain := rfl
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem upper : T.score T.chosen ≤ T.value := by
  obtain ⟨n0,n1,n2,_,_⟩ := T.lengths
  have := T.gain_bounds
  have := T.limits
  apply (T.peak_spec T.chosen T.value (T.r+1)).mpr
  intro i hi
  unfold cost value
  split <;> first | omega | split <;> first | omega | split <;> omega

theorem achieved : T.Allows T.chosen ∧ T.score T.chosen = T.value :=
  ⟨T.feasible,Nat.le_antisymm T.upper (T.lower T.chosen T.feasible)⟩

theorem minimax (q : Nat) :
    (∃ R, T.Allows R ∧ T.score R ≤ q) ↔
    T.r + min ((T.delta + 1) / 2) (T.r + 1 - T.hi) ≤ q := by
  constructor
  · rintro ⟨R,h,w⟩
    exact Nat.le_trans (T.lower R h) w
  · intro h
    exact ⟨T.chosen,T.feasible,Nat.le_trans T.upper h⟩

theorem bound : T.value ≤ T.r + T.ceiling := by
  have := T.limits
  unfold value gain ceiling
  omega

theorem equality :
    T.value = T.r + T.ceiling ↔
    2 * T.ceiling - 1 ≤ T.delta ∧ T.hi ≤ T.r + 1 - T.ceiling := by
  have := T.positive
  have := T.bound
  unfold value gain ceiling at *
  omega

theorem sharp_range (eq : T.value = T.r + T.ceiling) :
    T.b = T.high ∧ T.high < T.r+1 ∧ T.a < T.r+1 ∧
    2 * T.ceiling - 1 ≤ min T.a T.c ∧ T.hi ≤ T.r+1-T.ceiling := by
  have spec := T.equality.mp eq
  have pos : 1 ≤ T.ceiling := by have := T.positive; unfold ceiling; omega
  have := T.b_bounds
  have := T.limits
  unfold delta hi lo at *
  unfold b at *
  omega

theorem congruent_one (q : Nat) (residue : T.r = 3*q+1) :
    T.value = T.r + T.ceiling ↔
    T.a = 2*q+1 ∧ T.c = 2*q+1 ∧ T.high = 2*q+1 := by
  constructor
  · intro eq
    obtain ⟨eh,_,_,lower,upper⟩ := T.sharp_range eq
    have := T.mono
    unfold ceiling hi at *
    omega
  · intro h
    apply T.equality.mpr
    unfold ceiling delta hi b
    omega

def exampleTable (r : Nat) (hr : 1 ≤ r) : Table :=
  ⟨r,2*((r+2)/3)-1,2*((r+2)/3)-1,2*((r+2)/3)-1,hr,by omega,Nat.le_refl _,by omega⟩

theorem sharp (r : Nat) (hr : 1 ≤ r) :
    ∃ S : Table, S.r = r ∧ S.value = r + (r+2)/3 := by
  refine ⟨exampleTable r hr,rfl,(exampleTable r hr).equality.mpr ?_⟩
  unfold ceiling delta hi b exampleTable
  dsimp only
  omega

#print axioms descending
#print axioms peak_spec
#print axioms lower
#print axioms achieved
#print axioms minimax
#print axioms bound
#print axioms equality
#print axioms sharp_range
#print axioms congruent_one
#print axioms sharp
end Table
end Two
