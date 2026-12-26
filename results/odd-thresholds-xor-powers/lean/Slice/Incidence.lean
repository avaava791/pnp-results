import Slice.EvenLabels

/-! A whole block (none) produces one whole-block label. An edge (some j)
produces its two incident vertex labels, counted with multiplicity. -/

namespace Slice.Incidence
open Slice.Block Slice.EvenLabels

variable {m k q e L : Nat}

def expand (L : Nat) : Option Nat → List (Option Nat)
  | none => [none]
  | some j => [some j, some (if j + 1 < L then j+1 else 0)]

def mult (xs : List (Option Nat)) (i : Nat) := xs.count (some i)

theorem expansion_full (xs : List (Option Nat)) :
    (xs.flatMap (expand L)).count none = xs.count none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp [expand,ih]

theorem expansion_degree (xs : List (Option Nat))
    (i : Nat) (hi : 0 < i) (ht : i < L) :
    (xs.flatMap (expand L)).count (some i) = mult xs (i-1) + mult xs i := by
  unfold mult
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | none => simp [expand,ih]
    | some j =>
      have eq : (if j+1 < L then j+1 else 0) = i ↔ j = i-1 := by
        split <;> omega
      simp only [List.flatMap_cons,expand,List.cons_append,List.nil_append,
        List.count_cons,beq_iff_eq,Option.some.injEq,eq,ih]
      omega

theorem mult_sum (xs : List (Option Nat)) (L : Nat) :
    cycle_total (mult xs) L =
      xs.countP (fun a => match a with | none => false | some j => decide (j < L)) := by
  induction L with
  | zero =>
    have h : (fun a : Option Nat => match a with
      | none => false | some j => decide (j < 0)) = fun _ => false := by
      funext a; cases a <;> simp
    rw [h]
    simp [cycle_total]
  | succ L ih =>
    have split : cycle_total (mult xs) (L+1) = cycle_total (mult xs) L + mult xs L := by
      simp [cycle_total,List.range_succ]
    rw [split,ih]
    unfold mult
    clear ih split
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases a with
      | none => simp [ih]
      | some j =>
        simp only [List.countP_cons,List.count_cons,beq_iff_eq,Option.some.injEq,
          decide_eq_true_eq] at *
        split <;> split <;> split <;> omega

theorem expansion_length (xs : List (Option Nat))
    (valid : ∀ j, some j ∈ xs → j < L) :
    xs.length = cycle_total (mult xs) L + (xs.flatMap (expand L)).count none := by
  rw [expansion_full,mult_sum]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have prev := ih (fun j hj => valid j (by simp [hj]))
    cases a with
    | none =>
      simp
      omega
    | some j =>
      have hj := valid j (by simp)
      simp [hj]
      omega

/-- No parity, degree, or total-count identities need to be assumed.
    The sole combinatorial input is the list of raw occurrences together
    with a permutation witnessing how the flat decomposes into pieces. -/
theorem from_expansion (xs : List (Piece m)) (lab : Piece m → Option Nat)
    (hf : flatOutput xs) (hi : faithful xs) (hk : 2 ≤ k) (he : e+2*k < q)
    (hw : ∀ a ∈ xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a)
    (hm : unitCount xs * q = 2 * (m+e)) (even : unitCount xs % 2 = 0)
    (hr : RigidLabels e xs lab)
    (raw : List (Option Nat)) (hl : 0 < L)
    (valid : ∀ j, some j ∈ raw → j < L)
    (perm : (xs.map lab).Perm (raw.flatMap (expand L)))
    (odd : raw.length % 2 = 1) :
    L ≤ raw.length := by
  apply near_odd_cycle xs lab hf hi hk he hw hm even hr (mult raw) hl _ _ odd
  · intro i h1 h2
    rw [perm.count_eq]
    exact expansion_degree raw i h1 h2
  · rw [perm.count_eq]
    exact expansion_length raw valid


/-- A whole occurrence has six units of width. An endpoint has one. -/
def weight : Option Nat → Nat
  | none => 6
  | some _ => 1

theorem expanded_units (raw : List (Option Nat)) :
    ((raw.flatMap (expand L)).map weight).sum = 2 * (raw.length + 2 * raw.count none) := by
  induction raw with
  | nil => simp
  | cons a raw ih =>
    cases a <;> simp [expand,weight,ih] <;> omega

theorem piece_units (xs : List (Piece m)) (lab : Piece m → Option Nat)
    (raw : List (Option Nat))
    (perm : (xs.map lab).Perm (raw.flatMap (expand L)))
    (units : ∀ a ∈ xs, a.units = weight (lab a)) :
    unitCount xs = 2 * (raw.length + 2 * raw.count none) := by
  have e : xs.map Piece.units = (xs.map lab).map weight := by
    rw [List.map_map]
    exact List.map_congr_left units
  unfold unitCount
  rw [e,(perm.map weight).sum_nat,expanded_units]

/-- At equality for d=6q, stripping 2q free dimensions from each edge
    leaves exactly q*(number of occurrences + twice the whole blocks)
    parameters. Both the unit-count identity and its parity now follow. -/
theorem exact_cycle (xs : List (Piece m)) (lab : Piece m → Option Nat)
    (hf : flatOutput xs) (hi : faithful xs) (hk : 2 ≤ k) (hq : 2*k < q)
    (hw : ∀ a ∈ xs, a.d = a.units*q ∧ ThirdAt k a)
    (hr : RigidLabels 0 xs lab)
    (raw : List (Option Nat)) (hl : 0 < L)
    (valid : ∀ j, some j ∈ raw → j < L)
    (perm : (xs.map lab).Perm (raw.flatMap (expand L)))
    (units : ∀ a ∈ xs, a.units = weight (lab a))
    (dimension : m = (raw.length + 2 * raw.count none) * q)
    (odd : raw.length % 2 = 1) :
    L ≤ raw.length := by
  have us := piece_units xs lab raw perm units
  have hw' : ∀ a ∈ xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a := by
    intro a ha
    refine ⟨?_,hw a ha⟩
    rw [units a ha]
    cases lab a <;> simp [weight]
  have hm : unitCount xs * q = 2 * (m+0) := by
    rw [us,Nat.mul_assoc,Nat.add_zero,← dimension]
  exact from_expansion xs lab hf hi hk (by omega) hw' hm (by omega) hr raw hl valid perm odd


/-- Dimension loss for a list of linear observations of bounded width. -/
theorem omitted_rank {t width : Nat} (extra : List (Piece t))
    (hw : ∀ b ∈ extra, b.d ≤ width) :
    t ≤ dimS (vanish extra) + extra.length * width := by
  induction extra with
  | nil =>
    have h : vanish ([] : List (Piece t)) = fun _ => True := by
      funext x; simp [vanish]
    simp [h,dimS,sizeOfSet,mark,total_const,Nat.log2_two_pow]
  | cons b bs ih =>
    have := ih (fun c hc => hw c (by simp [hc]))
    have h := rank_step b bs
    have h1 := (dimS_spec (reach_sub b bs)).1
    have h2 := hw b (by simp)
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- The discarded words together with the retained parameters must
    distinguish the original directions. The discarded words need not
    be independent. Their linear maps are stored in Piece.h. -/
theorem retained_rank {t : Nat} (proj : Word t → Word m) (hp : Lin proj)
    (extra : List (Piece t)) (hw : ∀ b ∈ extra, b.d ≤ 2*q)
    (faith : ∀ u, proj u = zero m → vanish extra u → u = zero t) :
    t ≤ m + extra.length * (2*q) := by
  let head : Piece t := ⟨m,1,proj,fun _ => false,hp⟩
  have hf : faithful (head::extra) := by
    intro u hu
    exact faith u (hu head (by simp)) (fun b hb => hu b (by simp [hb]))
  have zeroK := faithful_dim _ hf
  have rank := rank_step head extra
  have bound : dimS (reach head extra) ≤ m := (dimS_spec (reach_sub head extra)).1
  have loss := omitted_rank extra hw
  omega

/-- Only one word of width at most 2q is lost per edge. A whole
    occurrence loses none. The flag bound on the surviving pieces
    forces equality in both dimension estimates at or above half width. -/
theorem residual_dimension {t : Nat} (xs : List (Piece m)) (lab : Piece m → Option Nat)
    (hf : flatOutput xs) (hi : faithful xs) (hk : 2 ≤ k) (hq : 2*k < q)
    (hw : ∀ a ∈ xs, a.d = a.units*q ∧ ThirdAt k a)
    (raw : List (Option Nat)) (perm : (xs.map lab).Perm (raw.flatMap (expand L)))
    (units : ∀ a ∈ xs, a.units = weight (lab a))
    (proj : Word t → Word m) (hp : Lin proj) (extra : List (Piece t))
    (extra_width : ∀ b ∈ extra, b.d ≤ 2*q)
    (extra_count : extra.length + raw.count none = raw.length)
    (faith : ∀ u, proj u = zero m → vanish extra u → u = zero t)
    (large : 3 * raw.length * q ≤ t) :
    t = 3 * raw.length * q ∧ m = (raw.length + 2 * raw.count none) * q := by
  have hw' : ∀ a ∈ xs, regularWidth q k a := by
    intro a ha
    obtain ⟨width,third⟩ := hw a ha
    refine ⟨?_,width,third_implies_strong a hk third⟩
    rw [units a ha]
    cases lab a <;> simp [weight]
  have upper := (flag_balance xs hf hi (by omega) (by omega) hw').1
  rw [piece_units xs lab raw perm units,Nat.mul_assoc] at upper
  have lower := retained_rank proj hp extra extra_width faith
  have ident : (raw.length + 2 * raw.count none) * q + extra.length * (2*q) =
      3 * raw.length * q := by
    rw [← Nat.mul_assoc extra.length,← Nat.add_mul,Nat.mul_comm extra.length 2]
    have e : raw.length + 2 * raw.count none + 2 * extra.length = 3 * raw.length := by omega
    rw [e]
  omega

/-- Combining the dimension derivation with actual label expansion
    yields an odd-length lower bound from the original half-width test. -/
theorem projected_cycle {t : Nat} (xs : List (Piece m)) (lab : Piece m → Option Nat)
    (hf : flatOutput xs) (hi : faithful xs) (hk : 2 ≤ k) (hq : 2*k < q)
    (hw : ∀ a ∈ xs, a.d = a.units*q ∧ ThirdAt k a)
    (hr : RigidLabels 0 xs lab)
    (raw : List (Option Nat)) (hl : 0 < L)
    (valid : ∀ j, some j ∈ raw → j < L)
    (perm : (xs.map lab).Perm (raw.flatMap (expand L)))
    (units : ∀ a ∈ xs, a.units = weight (lab a))
    (proj : Word t → Word m) (hp : Lin proj) (extra : List (Piece t))
    (extra_width : ∀ b ∈ extra, b.d ≤ 2*q)
    (extra_count : extra.length + raw.count none = raw.length)
    (faith : ∀ u, proj u = zero m → vanish extra u → u = zero t)
    (large : 3 * raw.length * q ≤ t) (odd : raw.length % 2 = 1) :
    t = 3 * raw.length * q ∧ L ≤ raw.length := by
  obtain ⟨dt,dm⟩ := residual_dimension xs lab hf hi hk hq hw raw perm units
    proj hp extra extra_width extra_count faith large
  exact ⟨dt,exact_cycle xs lab hf hi hk hq hw hr raw hl valid perm units dm odd⟩

end Slice.Incidence
