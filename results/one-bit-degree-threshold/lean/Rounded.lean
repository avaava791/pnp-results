import Capacity
import Essential
import Refine

namespace Rounded
open List Cone HalfFamily Cut
variable {V : Type}

def cross (ids : List V) (miss : V → List Nat) (reads : V → Nat → Bool) (i : V) :=
  ((ids.flatMap miss).filter (reads i)).length

def touch (miss : V → List Nat) (reads : V → Nat → Bool) (i : V) (a : Nat) : Bool :=
  decide (a ∈ miss i) || reads i a

theorem remaining {ids js : List V} {own miss : V → List Nat} {n : Nat}
    (blk : Blocks ids own n) (sub : ∀ i ∈ ids, (miss i).Sublist (own i))
    (reads : V → Nat → Bool) (small : js ⊆ ids) (nd : js.Nodup) (i : V) :
    ((js.flatMap miss).filter (touch miss reads i)).length ≤
      (miss i).length + cross ids miss reads i := by
  have part : Blocks js own n :=
    ⟨nd,fun j hj => blk.distinct j (small hj),fun j hj => blk.inside j (small hj),
      fun j hj k hk => blk.apart j (small hj) k (small hk)⟩
  have unique := flat_unique part miss (fun j hj => sub j (small hj))
  unfold cross
  rw [← length_append]
  apply List.Nodup.length_le_of_subset (unique.filter _)
  intro a ha
  obtain ⟨h,r⟩ := mem_filter.mp ha
  rw [touch,Bool.or_eq_true,decide_eq_true_iff] at r
  apply mem_append.mpr
  rcases r with inside|rd
  · exact Or.inl inside
  obtain ⟨j,hj,m⟩ := mem_flatMap.mp h
  exact Or.inr (mem_filter.mpr ⟨mem_flatMap.mpr ⟨j,small hj,m⟩,rd⟩)

theorem integer {ids : List V} {own miss : V → List Nat} {n : Nat}
    (blk : Blocks ids own n) (sub : ∀ i ∈ ids, (miss i).Sublist (own i))
    (reads : V → Nat → Bool) (w : V → Nat) (D b : Nat)
    (pay : ∀ i ∈ ids, ((miss i).length + cross ids miss reads i) * w i <
      (miss i).length * (D+1))
    (limit : ∀ (rep : V → Nat) (ys : List V), ys ⊆ ids → ys.Nodup →
      (∀ i ∈ ys, rep i ∈ miss i) →
      ys.Pairwise (fun i j => reads i (rep j) = false) → ys.length ≤ b) :
    (ids.map w).sum ≤ b * D := by
  classical
  refine Capacity.bound ids miss (touch miss reads) w D b ?_ ?_ ?_ blk.unique
  · intro i _ a ha
    simp [touch,ha]
  · intro js inc uniq i hi
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (remaining blk sub reads inc uniq i)) (pay i (inc hi))
  · intro rep ys inc uniq hidden ord
    apply limit rep ys inc uniq hidden
    apply ord.imp
    intro i j h
    unfold touch at h
    cases e : reads i (rep j) <;> simp_all only [Bool.or_true,Bool.true_eq_false]

/-- Arbitrary disjoint Boolean targets with all listed variables essential.
    Reads may be any upper bound on dependence, including syntactic reachability.
    A positive-representative list in each block suffices. -/
theorem tasks {P : Plan V} {ids : List V} {own miss : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Essential.Targets ids own n f)
    (ok : Essential.Correct P ids n f)
    (sub : ∀ i ∈ ids, (miss i).Sublist (own i))
    (reads : V → Nat → Bool)
    (sound : ∀ i ∈ ids, ∀ a, Depends (P.localD i) a → reads i a = true)
    (out : ∀ i ∈ ids, ∀ a ∈ miss i, reads i a = false)
    (w : V → Nat) (D : Nat)
    (pay : ∀ i ∈ ids, ((miss i).length + cross ids miss reads i) * w i <
      (miss i).length * (D+1)) :
    (ids.map w).sum ≤ P.out.length * D := by
  apply integer blk sub reads w D _ pay
  intro rep ys inc uniq hidden ord
  apply Essential.order_bound (rep:=rep) blk goal ok inc uniq
  · intro i hi
    exact ⟨(sub i (inc hi)).subset (hidden i hi),fun d =>
      Bool.noConfusion ((out i (inc hi) _ (hidden i hi)).symm.trans (sound i (inc hi) _ d))⟩
  · apply ord.imp_of_mem
    intro i j hi _ no dep
    exact Bool.noConfusion (no.symm.trans (sound i (inc hi) _ dep))

/-- Parity alone only needs omissions at one sufficiently frequent word. -/
theorem parity {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {m : Bits} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m)
    (w : V → Nat) (D : Nat)
    (pay : ∀ i ∈ ids,
      ((lost P n m own i).length + cross ids (lost P n m own) (sees P n m) i) * w i <
        (lost P n m own i).length * (D+1)) :
    (ids.map w).sum ≤ P.out.length * D := by
  classical
  apply integer (miss:=lost P n m own) blk (fun _ _ => filter_sublist)
    (sees P n m) w D _ pay
  intro rep ys inc uniq hidden ord
  apply order_bound blk ok big inc hidden uniq
  apply ord.imp
  intro i j h d
  exact Bool.noConfusion
    (h.symm.trans (show sees P n m i (rep j) = true from decide_eq_true d.2))

/-- Count real input wires, not truth-table evaluations. -/
def wired (P : Plan V) (i : V) (a : Nat) : Bool :=
  decide (Wire.input a ∈ trace (P.localD i).gates [(P.localD i).out])

def omitted (P : Plan V) (own : V → List Nat) (i : V) : List Nat :=
  (own i).filter fun a => !(wired P i a)

theorem wired_sound (P : Plan V) (i : V) (a : Nat) (dep : Depends (P.localD i) a) :
    wired P i a = true := by
  obtain ⟨x,m,diff⟩ := dep
  apply decide_eq_true
  apply Classical.byContradiction
  intro no
  apply diff
  apply trace_sound _ [(P.localD i).out] _ _ _ _ _ mem_cons_self
  intro j hj
  have ne : a ≠ j := by intro e; subst j; exact no hj
  rw [flip_other x a j ne]

theorem wires {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Essential.Targets ids own n f)
    (ok : Essential.Correct P ids n f) (d : Nat)
    (scarce : ∀ i ∈ ids, cross ids (omitted P own) (wired P) i <
      (omitted P own i).length * d) : ids.length ≤ P.out.length * d := by
  have h := tasks (miss:=omitted P own) blk goal ok (fun _ _ => filter_sublist)
    (wired P) (fun i _ => wired_sound P i) (by
      intro i _ a ha
      simpa using (mem_filter.mp ha).2) (fun _ => 1) d (by
        intro i hi
        rw [Nat.mul_one,Nat.mul_succ]
        have u := scarce i hi
        omega)
  rwa [GatePartition.uniform_sum,Nat.one_mul] at h

end Rounded
