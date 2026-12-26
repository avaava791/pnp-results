import Slice.Sharp
import Slice.Interpolate
import Slice.Charts

/-!
A saturating counter on 2^(m^2) states.  In the machine graph both extra
edges meet the tip.  There are 2^(m^2)-1 transitions up to the first hit,
so the threshold for this variant is 2^(m^2+1)-1.

The input hypothesis concerns one-copy restrictions and one chart per
legal edge.  It imposes no conditions on the threshold or on joint flats.
-/
namespace Slice.CounterFamily
open Slice.Layers Slice.Realize Slice.MachineColour Slice.Interpolate

abbrev State (m : Nat) := Fin (2^(m^2))

def start (m : Nat) : State m := ⟨0,Nat.pow_pos (by decide)⟩
def goal (m : Nat) : State m :=
  ⟨2^(m^2)-1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩
def step (m : Nat) (x : State m) : State m :=
  ⟨min (goal m).val (x.val+1), Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (goal m).isLt⟩

theorem goal_fixed (m : Nat) : step m (goal m) = goal m := by
  apply Fin.ext
  exact Nat.min_eq_left (Nat.le_succ _)

theorem run_value (m n : Nat) (x : State m) :
    (TraceLength.run (step m) x n).val = min (goal m).val (x.val+n) := by
  induction n generalizing x with
  | zero =>
    have hx := x.isLt
    change x.val = min (2^(m^2)-1) (x.val+0)
    omega
  | succ n ih =>
    rw [TraceLength.run,ih]
    change min (goal m).val (min (goal m).val (x.val+1) + n) = _
    omega

theorem first_hit (m : Nat) :
    TraceLength.First (step m) (start m) (goal m) (2^(m^2)-1) := by
  constructor
  · apply Fin.ext
    rw [run_value]
    simp [start,goal]
  · intro i hi he
    have e := congrArg Fin.val he
    rw [run_value] at e
    change min (2^(m^2)-1) (0+i) = 2^(m^2)-1 at e
    omega

theorem state_count {m : Nat} (hm : 1 ≤ m) : 2 ≤ 2^(m^2) := by
  have a : 1 ≤ m^2 := Nat.pow_pos hm
  exact Nat.pow_le_pow_right (by decide : 0 < 2) a

theorem length_eq {m : Nat} (hm : 1 ≤ m) :
    2 * max (2^(m^2)-1) 1 + 1 = 2^(m^2+1)-1 := by
  have := state_count hm
  rw [Nat.pow_succ 2 (m^2), Nat.max_eq_left (show 1 ≤ 2^(m^2)-1 by omega)]
  omega

/-- Least odd multiplicity with equality of the two actual optima. -/
def First {d : Nat} (f : Word d → Bool) (fixed : Bool) (n : Nat) : Prop :=
  n%2=1 ∧ Sharp.Equality f fixed n ∧
  ∀ j, j%2=1 → Sharp.Equality f fixed j → n ≤ j

/-- Any upper bound for the finite first odd thresholds at input width d. -/
def Upper (d : Nat) (fixed : Bool) (limit : Nat) : Prop :=
  ∀ (f : Word d → Bool) n, First f fixed n → n ≤ limit

variable {m d m₀ q p : Nat} {f : Word d → Bool}

/-- The same function attains the same first odd threshold in both conventions. -/
theorem exact_threshold (hm : 1 ≤ m) (hq : 4 < q)
    {A : Tables (State m) q} {H : V (State m) → Word q → Bool}
    (s : Single (step m) (start m) (goal m) A p f)
    (charts : EdgeAtlas (step m) (start m) (goal m) f H (2*q+p)) :
    ∀ fixed, First f fixed (2^(m^2+1)-1) := by
  intro fixed
  rw [← length_eq hm]
  exact ⟨by omega,Sharp.exact_threshold s hq charts fixed (goal_fixed m) (first_hit m)⟩

def blockWidth (m : Nat) := m + b m

theorem block_large (m : Nat) : 4 < blockWidth m := by
  unfold blockWidth b h
  omega

/-- The d - width m unused coordinates enter both the score and the
    free part of the chart. At the base width this number is zero. -/
def Local (m : Nat) {d : Nat} (f : Word d → Bool) : Prop :=
  ∃ (A : Tables (State m) (blockWidth m))
    (H : V (State m) → Word (blockWidth m) → Bool),
    Single (step m) (start m) (goal m) A (d-width m) f ∧
    EdgeAtlas (step m) (start m) (goal m) f H (2*blockWidth m+(d-width m))

def Family (m₀ : Nat) : Prop :=
  ∀ m, m₀ ≤ m → ∀ d, width m ≤ d → ∃ f : Word d → Bool, Local m f

/-- Only unpadded functions are needed. No relation between different
    values of m is required. -/
def Base (m₀ : Nat) : Prop :=
  ∀ m, m₀ ≤ m → ∃ f : Word (width m) → Bool, Local m f

theorem family_of_base (base : Base m₀) : Family m₀ := by
  intro m hm d hd
  obtain ⟨f,A,H,s,atlas⟩ := base m hm
  rw [Nat.sub_self] at s atlas
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
  have cap : Block.dimS (SeedGuard.trim (SeedGuard.all (width m+r))
      (back (d:=width m) r)) ≤ r :=
    SeedGuard.injective_bound (SeedGuard.trim_sub (SeedGuard.all_sub _) (back_lin _ r))
      (front_lin _ r) (fun x hx hx' => joint_zero x hx' hx.2)
  refine ⟨fun x => f (back r x),A,H,?_,?_⟩
  · simpa only [Nat.zero_add,Nat.add_sub_cancel_left] using
      Charts.single_extend s (back_lin (width m) r) cap
  · simpa only [Nat.add_zero,Nat.add_sub_cancel_left] using Charts.atlas_padded atlas r

/-- A formulation in terms of translates, the local geometric tests
    on flats of dimension at least 3q, and charts for legal edges. -/
def Geometry (m₀ : Nat) : Prop :=
  ∀ m, m₀ ≤ m → ∃ (f : Word (6*blockWidth m) → Bool)
    (A : Tables (State m) (blockWidth m))
    (H : V (State m) → Word (blockWidth m) → Bool),
    Charts.Whole A f ∧ Charts.Core (step m) (start m) (goal m) A (h m) f ∧
    EdgeAtlas (step m) (start m) (goal m) f H (2*blockWidth m)

theorem base_of_geometry (geo : Geometry m₀) : Base m₀ := by
  intro m hm
  obtain ⟨f,A,H,whole,core,atlas⟩ := geo m hm
  have hh : 2 ≤ h m := Nat.le_trans (by decide) (basic m).1
  have hq : 2*h m ≤ blockWidth m := by unfold blockWidth b; omega
  refine ⟨f,A,H,?_,?_⟩
  · rw [Nat.sub_self]
    exact Charts.single_core hh hq whole core
  · rw [Nat.sub_self,Nat.add_zero]
    exact atlas

theorem local_first (hm : 1 ≤ m) (geo : Local m f) :
    ∀ fixed, First f fixed (2^(m^2+1)-1) := by
  obtain ⟨A,H,s,charts⟩ := geo
  exact exact_threshold hm (block_large m) s charts

theorem selected_first (base : Family m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ d) (hd₀ : 12*m₀ ≤ d) :
    ∃ f : Word d → Bool, ∀ fixed, First f fixed (2^((choose d)^2+1)-1) := by
  obtain ⟨hw,hc,_⟩ := selected_width d hd
  obtain ⟨f,geo⟩ := base (choose d) (by omega) d hw
  exact ⟨f,local_first (Nat.le_trans hm₀ (by omega)) geo⟩

theorem lower_bound (base : Family m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ d) (hd₀ : 12*m₀ ≤ d)
    {fixed : Bool} {limit : Nat} (bound : Upper d fixed limit) :
    2^((choose d)^2+1)-1 ≤ limit ∧
    d^2 / 36 ≤ limit.log2 + d * (21 + 7*(d+2).log2) ∧
    d^2 ≤ 144 * limit.log2 := by
  obtain ⟨f,hf⟩ := selected_first base hm₀ hd hd₀
  have lower := bound f _ (hf fixed)
  refine ⟨lower,?_⟩
  rw [Nat.pow_succ 2 ((choose d)^2)] at lower
  have pos : 0 < 2^((choose d)^2) := Nat.pow_pos (by decide)
  have log := (Nat.le_log2 (show limit ≠ 0 by omega)).mpr
    (show 2^((choose d)^2) ≤ limit by omega)
  have h := deficit d hd
  have g : d^2 ≤ 144 * (choose d)^2 := by
    have := Nat.pow_le_pow_left (selected_width d hd).2.1 2
    grind
  omega

/-- The quantitative conclusion from unpadded single-copy geometric
    tests. The same family works for affine and constant output. -/
theorem lower_bound_of_geometry (geo : Geometry m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ d) (hd₀ : 12*m₀ ≤ d)
    {fixed : Bool} {limit : Nat} (bound : Upper d fixed limit) :
    2^((choose d)^2+1)-1 ≤ limit ∧
    d^2 / 36 ≤ limit.log2 + d * (21 + 7*(d+2).log2) ∧
    d^2 ≤ 144 * limit.log2 :=
  lower_bound (family_of_base (base_of_geometry geo)) hm₀ hd hd₀ bound

/-- A maximum must itself be attained by a function of this width. -/
def Maximum (d : Nat) (fixed : Bool) (limit : Nat) : Prop :=
  Upper d fixed limit ∧ ∃ f : Word d → Bool, First f fixed limit

def branch (f g : Word d → Bool) : Word (d+1) → Bool
  | .cons false x => f x
  | .cons true x => g x

theorem finite_functions (d : Nat) :
    ∃ xs : List (Word d → Bool), ∀ f, f ∈ xs := by
  induction d with
  | zero =>
    refine ⟨[fun _ => false,fun _ => true],fun f => ?_⟩
    have e : f = fun _ => f .nil := by funext x; cases x; rfl
    rw [e]
    cases f .nil <;> simp
  | succ d ih =>
    obtain ⟨xs,hxs⟩ := ih
    refine ⟨xs.flatMap (fun u => xs.map (branch u)),fun f => ?_⟩
    let l := fun x : Word d => f (.cons false x)
    let r := fun x : Word d => f (.cons true x)
    refine List.mem_flatMap.mpr ⟨l,hxs _,List.mem_map.mpr ⟨r,hxs _,?_⟩⟩
    funext x
    cases x with
    | cons b x => cases b <;> rfl

theorem maximum_exists {fixed : Bool} {n : Nat} (seed : First f fixed n) :
    ∃ limit, Maximum d fixed limit := by
  classical
  have partialMax (xs : List (Word d → Bool)) :
      ∃ t, (∃ g : Word d → Bool, First g fixed t) ∧
        ∀ g ∈ xs, ∀ j, First g fixed j → j ≤ t := by
    induction xs with
    | nil => exact ⟨n,⟨f,seed⟩,by simp⟩
    | cons g xs ih =>
      obtain ⟨t,att,ub⟩ := ih
      by_cases larger : ∃ j, First g fixed j ∧ t < j
      · obtain ⟨j,hj,ht⟩ := larger
        refine ⟨j,⟨g,hj⟩,?_⟩
        intro h hh i hi
        rcases List.mem_cons.mp hh with rfl|hmem
        · exact hi.2.2 j hj.1 hj.2.1
        · exact Nat.le_trans (ub h hmem _ hi) (Nat.le_of_lt ht)
      · refine ⟨t,att,?_⟩
        intro h hh i hi
        rcases List.mem_cons.mp hh with rfl|hmem
        · exact Nat.le_of_not_lt (fun ht => larger ⟨i,hi,ht⟩)
        · exact ub h hmem i hi
  obtain ⟨xs,all⟩ := finite_functions d
  obtain ⟨limit,att,ub⟩ := partialMax xs
  exact ⟨limit,fun g => ub g (all g),att⟩

/-- Existence and lower bounds for the actual maximum, without a
    monotonicity, attainment, or threshold assumption. -/
theorem maximal_lower (geo : Geometry m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ d) (hd₀ : 12*m₀ ≤ d) (fixed : Bool) :
    ∃ limit, Maximum d fixed limit ∧ 2^((choose d)^2+1)-1 ≤ limit ∧
    d^2 / 36 ≤ limit.log2 + d * (21 + 7*(d+2).log2) ∧
    d^2 ≤ 144 * limit.log2 := by
  have family := family_of_base (base_of_geometry geo)
  obtain ⟨g,hg⟩ := selected_first family hm₀ hd hd₀
  obtain ⟨limit,hmax⟩ := maximum_exists (hg fixed)
  exact ⟨limit,hmax,lower_bound family hm₀ hd hd₀ hmax.1⟩

end Slice.CounterFamily
