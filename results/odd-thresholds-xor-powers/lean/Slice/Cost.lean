import Slice.Extremal

/-! The costs in the paper are least codimensions. All multiplicities,
including zero, have an attained optimum on a nonempty affine flat.
The computation below uses the affine two-copy cost for both conventions.
Natural subtraction is proved exact before comparing either cost. -/
namespace Slice.Cost
open Slice.Block Slice.Certificate

variable {D m n c : Nat} {f : Word D → Bool} {fixed : Bool}

/-- A point is always a witness, for affine or constant output. -/
theorem point (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    Sharp.ExistsDim f fixed n 0 := by
  let u := fun _ : Word 0 => zero D
  have hu : Lin u := ⟨rfl,fun _ _ => (selfAdd _).symm⟩
  let b : Piece 0 := ⟨D,1,u,fun x => f (xorWord (zero D) x),hu⟩
  refine ⟨List.replicate n b,List.length_replicate,?_,?_,?_,?_⟩
  · intro t ht
    exact ⟨u,hu,zero D,(List.mem_replicate.mp ht).2⟩
  · intro x _
    cases x
    rfl
  · intro x y z
    cases x
    cases y
    cases z
    simp [mixed,deriv,xorWord,zero]
  · intro _ x
    cases x
    rfl

theorem ambient (w : Sharp.ExistsDim f fixed n m) : m ≤ n*D := by
  apply Sharp.cap _ w
  intro x P hp
  have := (dimS_spec hp).1
  have := (dimS_spec (directions_sub (fun y => f (xorWord x y)) hp)).1
  unfold weightOf
  omega

theorem max_exists (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    ∃ m, Sharp.MaxAt f fixed n m := by
  have aux (k : Nat) : ∃ m, Sharp.ExistsDim f fixed n m ∧
      ∀ t, t ≤ k → Sharp.ExistsDim f fixed n t → t ≤ m := by
    induction k with
    | zero => exact ⟨0,point f fixed n,fun _ h _ => h⟩
    | succ k ih =>
      by_cases next : Sharp.ExistsDim f fixed n (k+1)
      · exact ⟨k+1,next,fun _ h _ => h⟩
      · obtain ⟨m,hm,top⟩ := ih
        refine ⟨m,hm,fun t ht w => top t ?_ w⟩
        have : t ≠ k+1 := fun eq => next (eq ▸ w)
        omega
  obtain ⟨m,w,top⟩ := aux (n*D)
  exact ⟨m,w,fun t wt => top t (ambient wt) wt⟩

noncomputable def maxdim (f : Word D → Bool) (fixed : Bool) (n : Nat) :=
  Classical.choose (max_exists f fixed n)

theorem maximum_dimension (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    Sharp.MaxAt f fixed n (maxdim f fixed n) :=
  Classical.choose_spec (max_exists f fixed n)

/-- False asks for affine output and true asks for constant output. -/
noncomputable def cost (f : Word D → Bool) (fixed : Bool) (n : Nat) :=
  n*D - maxdim f fixed n

theorem dimension_cost (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    maxdim f fixed n + cost f fixed n = n*D :=
  Nat.add_sub_of_le (ambient (maximum_dimension f fixed n).1)

/-- An admissible flat of codimension c, expressed without subtraction. -/
def Feasible (f : Word D → Bool) (fixed : Bool) (n c : Nat) :=
  ∃ m, Sharp.ExistsDim f fixed n m ∧ m+c = n*D

theorem minimum (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    Feasible f fixed n (cost f fixed n) ∧
    ∀ c, Feasible f fixed n c → cost f fixed n ≤ c := by
  obtain ⟨w,h⟩ := maximum_dimension f fixed n
  have eq := dimension_cost f fixed n
  refine ⟨⟨_,w,eq⟩,?_⟩
  rintro c ⟨m,w',eq'⟩
  have := h _ w'
  omega

theorem balance (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    2 * maxdim f fixed n + 2 * cost f fixed n =
      n * maxdim f false 2 + n * cost f false 2 := by
  rw [← Nat.mul_add,← Nat.mul_add,dimension_cost,dimension_cost,Nat.mul_left_comm]

theorem lower (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    n * cost f false 2 ≤ 2 * cost f fixed n := by
  have cap := UpperIntrinsic.limit_of_max (maximum_dimension f false 2)
  obtain ⟨bs,len,cp,faith,aff,_⟩ := (maximum_dimension f fixed n).1
  have h := Certificate.dimension cap bs cp faith aff
  rw [len] at h
  have := balance f fixed n
  omega

theorem equality_iff (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    Sharp.Equality f fixed n ↔ 2 * cost f fixed n = n * cost f false 2 := by
  have := balance f fixed n
  have p := maximum_dimension f false 2
  have q := maximum_dimension f fixed n
  constructor
  · rintro ⟨u,v,rv,ru,eq⟩
    rw [Sharp.max_unique rv p, Sharp.max_unique ru q] at eq
    omega
  · intro h
    exact ⟨_,_,p,q,by omega⟩

/-- The first positive odd exact equality. Infinite thresholds have no
witness of this predicate. -/
def First (f : Word D → Bool) (fixed : Bool) (n : Nat) : Prop :=
  0 < n ∧ n%2 = 1 ∧ 2 * cost f fixed n = n * cost f false 2 ∧
    ∀ j, 0 < j → j%2 = 1 → 2 * cost f fixed j = j * cost f false 2 → n ≤ j

theorem first_iff (f : Word D → Bool) (fixed : Bool) (n : Nat) :
    First f fixed n ↔ CounterFamily.First f fixed n := by
  simp only [First,CounterFamily.First,equality_iff]
  constructor
  · rintro ⟨_,odd,yes,least⟩
    exact ⟨odd,yes,fun j oj => least j (by omega) oj⟩
  · rintro ⟨odd,yes,least⟩
    exact ⟨by omega,odd,yes,fun j _ => least j⟩

theorem first_upper (h : First f fixed n) :
    (cost f false 2)%2 = 0 ∧ cost f false 2 ≤ D ∧
      n < 8*2^((cost f false 2 + 1)^2 / 8) ∧ n < 8*2^((D+1)^2 / 8) := by
  obtain ⟨K,ref,upper⟩ := Extremal.first_upper ((first_iff _ _ _).mp h)
  rw [Sharp.max_unique ref (maximum_dimension f false 2)] at upper
  exact upper

def Maximum (D : Nat) (fixed : Bool) (M : Nat) : Prop :=
  (∀ (f : Word D → Bool) n, First f fixed n → n ≤ M) ∧
    ∃ f : Word D → Bool, First f fixed M

theorem maximum_iff (D : Nat) (fixed : Bool) (M : Nat) :
    Maximum D fixed M ↔ CounterFamily.Maximum D fixed M := by
  simp only [Maximum,CounterFamily.Maximum,CounterFamily.Upper,first_iff]

theorem maximum_upper (D : Nat) (fixed : Bool) :
    ∃ M, Maximum D fixed M ∧ M < 8*2^((D+1)^2 / 8) := by
  obtain ⟨M,att,upper⟩ := Extremal.maximum_upper D fixed
  exact ⟨M,(maximum_iff D fixed M).mpr att,upper⟩

theorem growth {m₀ : Nat}
    (lower : CounterFamily.Geometry m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ D) (hd₀ : 12*m₀ ≤ D) (fixed : Bool) :
    ∃ M, Maximum D fixed M ∧
      2^((Interpolate.choose D)^2+1)-1 ≤ M ∧
      D^2 / 36 ≤ M.log2 + D * (21 + 7*(D+2).log2) ∧
      D^2 ≤ 144 * M.log2 ∧ M < 8*2^((D+1)^2 / 8) := by
  obtain ⟨M,att,bounds⟩ := Extremal.growth lower hm₀ hd hd₀ fixed
  exact ⟨M,(maximum_iff D fixed M).mpr att,bounds⟩

end Slice.Cost

