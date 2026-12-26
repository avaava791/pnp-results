import Accounting
import Partition

namespace Cut
open List HalfFamily Cone
variable {V : Type}
noncomputable section
open scoped Classical

theorem min_item (f : Nat → Nat) (xs : List Nat) :
    ∃ a : Nat, (xs ≠ [] → a ∈ xs) ∧ ∀ z ∈ xs, f a ≤ f z := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha,h⟩ := ih
    by_cases s : xs = []
    · subst xs; exact ⟨x,by simp⟩
    by_cases le : f x ≤ f a
    · refine ⟨x,by simp,?_⟩
      intro z hz
      exact (mem_cons.mp hz).elim (by intro e;subst z; exact Nat.le_refl _)
        (fun u => Nat.le_trans le (h z u))
    · refine ⟨a,fun _ => mem_cons_of_mem _ (ha s),?_⟩
      intro z hz
      exact (mem_cons.mp hz).elim (by intro e;subst z;omega) (h z)

def edge (P : Plan V) (n : Nat) (m : Bits) (rep : V → Nat) (i j : V) :=
  i ≠ j ∧ Reads P n m i (rep j)

theorem order_bound {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m)
    {rep : V → Nat} {s : List V} (sub : s ⊆ ids)
    (hidden : ∀ i ∈ s, rep i ∈ lost P n m own i) (nd : s.Nodup)
    (ord : s.Pairwise (fun i j => ¬ edge P n m rep i j)) : s.length ≤ P.out.length := by
  let test := fun i x => eval (P.localD i) x m = xorOn x (own i)
  have hs := reverse_subset.mpr (show s ⊆ s from fun _ h => h)
  have disagree : ∀ i ∈ s.reverse, rep i < n ∧
      ∀ x ∈ cube n, test i x → ¬test i (Cone.flip x (rep i)) := by
    intro i hi
    have u := sub (hs hi)
    obtain ⟨a,b⟩ := lost_mem.mp (hidden i (hs hi))
    have lt := blk.inside _ u _ a
    refine ⟨lt,?_⟩
    intro x hx yes no
    unfold test at yes no
    have l : rep i < x.length := by rw [(cube_mem n _).mp hx]; exact lt
    rw [unchanged b hx,yes,toggle x _ _ a (blk.distinct i u) l] at no
    cases h : xorOn x (own i) <;> simp [h] at no
  have safe : ∀ i ∈ s.reverse, ∀ j ∈ s.reverse, i ≠ j → ¬ edge P n m rep i j →
      ∀ x ∈ cube n, test i x → test i (Cone.flip x (rep j)) := by
    intro i hi j hj ne absent x hx h
    have a := (lost_mem.mp (hidden j (hs hj))).1
    have notOwn := blk.apart i (sub (hs hi)) j (sub (hs hj)) ne _ a
    have no : ¬ Reads P n m i (rep j) := fun r => absent ⟨ne,r⟩
    unfold test
    rw [unchanged no hx,away _ _ _ notOwn]
    exact h
  have nr : s.reverse.Nodup := pairwise_reverse.mpr (nd.imp (fun e => Ne.symm e))
  let ys := Fibers.fiber (enc P) n m
  have good : ∀ x ∈ ys, ∀ i ∈ s.reverse, test i x := by
    intro x hx i hi
    have g := ok x (mem_filter.mp hx).1 i (sub (hs hi))
    rw [show enc P x = m from beq_iff_eq.mp (mem_filter.mp hx).2] at g
    exact g
  have h := Fibers.doubling n (edge P n m rep) rep test s.reverse disagree safe nr
    (pairwise_reverse.mpr ord) ys filter_sublist.subset ((cube_nodup n).sublist filter_sublist) good
  rw [length_reverse] at h
  have large : 2^n < 2^(P.out.length + 1) * ys.length := big
  apply Nat.le_of_not_gt
  intro high
  exact Nat.not_le.mpr large (Nat.le_trans
    (Nat.mul_le_mul_right ys.length (Nat.pow_le_pow_right (by decide) high)) h)

def charge (P : Plan V) (n : Nat) (m : Bits) (own : V → List Nat) (ids : List V)
    (rep : V → Nat) (i : V) :=
  (lost P n m own i).length *
    ((active P n m own ids).filter (fun j => decide (edge P n m rep j i))).length

theorem charge_le (P : Plan V) (n : Nat) (m : Bits) (own : V → List Nat) (ids : List V)
    (rep : V → Nat) (best : ∀ i, ∀ a ∈ lost P n m own i,
      load P n m ids (rep i) ≤ load P n m ids a) (i : V) :
    charge P n m own ids rep i ≤ ((lost P n m own i).map (load P n m ids)).sum := by
  have u : ((active P n m own ids).filter (fun j => decide (edge P n m rep j i))).length ≤
      load P n m ids (rep i) := by
    unfold active load
    rw [filter_filter]
    apply Sharing.shrink
    intro j _ h
    have a : edge P n m rep j i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
    exact decide_eq_true a.2
  exact Nat.le_trans (Nat.mul_le_mul_left _ u) (Sharing.sum_lower _ _ _ (best i))

theorem charge_sum (P : Plan V) (n : Nat) (m : Bits) (own : V → List Nat) (ids : List V)
    (rep : V → Nat) (best : ∀ i, ∀ a ∈ lost P n m own i,
      load P n m ids (rep i) ≤ load P n m ids a) :
    ((active P n m own ids).map (charge P n m own ids rep)).sum ≤
      ((ids.flatMap (lost P n m own)).map (load P n m ids)).sum := by
  have go : ∀ js : List V, ((active P n m own js).map (charge P n m own ids rep)).sum ≤
      ((js.flatMap (lost P n m own)).map (load P n m ids)).sum := by
    intro js
    induction js with
    | nil => exact Nat.le_refl _
    | cons i js ih =>
      unfold active at *
      rw [filter_cons,flatMap_cons,map_append,sum_append]
      split
      · rw [map_cons,sum_cons]
        exact Nat.add_le_add (charge_le P n m own ids rep best i) ih
      · exact Nat.le_trans ih (Nat.le_add_left _ _)
  exact go ids

theorem partition_charge {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m) :
    ∃ parts : List (List V), parts.flatten.Perm (active P n m own ids) ∧
      parts.length ≤ P.out.length ∧ (∀ g ∈ parts, g ≠ []) ∧
      GatePartition.price (fun i => (lost P n m own i).length) parts ≤
        ((ids.flatMap (lost P n m own)).map (load P n m ids)).sum := by
  obtain ⟨rep,hr⟩ := Classical.axiomOfChoice
    (fun i => min_item (load P n m ids) (lost P n m own i))
  let w := fun i => (lost P n m own i).length
  have ord : ∀ s : List V, s ⊆ active P n m own ids → s.Nodup →
      s.Pairwise (fun i j => ¬edge P n m rep i j) → s.length ≤ P.out.length := by
    intro s sub nd order
    refine order_bound blk ok big (fun _ h => (mem_filter.mp (sub h)).1) ?_ nd order
    exact fun i hi => (hr i).1 (length_pos_iff.mp (of_decide_eq_true (mem_filter.mp (sub hi)).2))
  obtain ⟨parts,pr,len,ne,fee⟩ := GatePartition.weighted (edge P n m rep) (active P n m own ids)
    (blk.unique.sublist filter_sublist) (fun _ h => h.1 rfl) P.out.length ord w
  exact ⟨parts,pr,len,ne,Nat.le_trans fee
    (charge_sum P n m own ids rep (fun i => (hr i).2))⟩

end
end Cut
