import Readers

/- A private circuit strictly smaller than the ordinary fan-in-two
   parity bound cannot occur at more than b sites. There is no
   independence or fixed representative assumption on the decoders. -/
namespace Cut
open List HalfFamily Cone
variable {V : Type}
noncomputable section
open scoped Classical

private theorem strict_sum (xs : List V) (f g : V → Nat) (ne : xs ≠ [])
    (lt : ∀ i ∈ xs, f i < g i) : (xs.map f).sum < (xs.map g).sum := by
  cases xs with
  | nil => contradiction
  | cons i xs =>
    have a := lt i (by simp)
    have b := GateTuran.sum_mono xs f g
      (fun j hj => Nat.le_of_lt (lt j (mem_cons_of_mem _ hj)))
    rw [map_cons, map_cons, sum_cons, sum_cons]
    omega

/-- A nonempty collection of short active decoders cannot read every
    bit that is missing from its owner's frozen decoder. -/
theorem unread_bit {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n)
    (big : Large P n m) (ne : ids ≠ [])
    (short : ∀ i ∈ ids, (P.localD i).gates.length < (own i).length ∧
        0 < (lost P n m own i).length) :
    ∃ i ∈ ids, ∃ a ∈ lost P n m own i, ∀ j ∈ ids, ¬ Reads P n m j a := by
  let bits := ids.flatMap (lost P n m own)
  have lt : (bits.map (load P n m ids)).sum < bits.length := by
    rw [total_load]
    unfold bits
    rw [length_flatMap]
    apply strict_sum _ _ _ ne
    intro i hi
    have h := one_decoder blk ok big hi
    obtain ⟨small, active⟩ := short i hi
    rw [ite_eq_left active] at h
    change _ < (lost P n m own i).length
    omega
  have free : ∃ a ∈ bits, load P n m ids a = 0 := by
    apply Classical.byContradiction
    intro no
    have le := GateTuran.sum_min bits (load P n m ids) 1
      (fun a ha => Nat.pos_of_ne_zero (fun hz => no ⟨a,ha,hz⟩))
    rw [Nat.mul_one] at le
    exact Nat.not_le.mpr lt le
  obtain ⟨a, ha, zero⟩ := free
  obtain ⟨i, hi, out⟩ := mem_flatMap.mp ha
  refine ⟨i, hi, a, out, ?_⟩
  intro j hj read
  have pos : 0 < load P n m ids a := length_pos_of_mem
    (mem_filter.mpr ⟨hj, show sees P n m j a = true from decide_eq_true read⟩)
  omega

/-- Representatives are chosen as sites are removed. In the resulting
    order no earlier decoder reads the representative of a later one. -/
theorem short_order {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n)
    (big : Large P n m)
    (short : ∀ i ∈ ids, (P.localD i).gates.length < (own i).length ∧
        0 < (lost P n m own i).length) :
    ∃ (rep : V → Nat) (ys : List V), ys.Perm ids ∧
      (∀ i ∈ ys, rep i ∈ lost P n m own i) ∧
      ys.Pairwise (fun i j => ¬edge P n m rep i j) := by
  suffices go : ∀ (fuel : Nat) (js : List V), js.length ≤ fuel → js ⊆ ids → js.Nodup →
      ∃ (rep : V → Nat) (ys : List V), ys.Perm js ∧
        (∀ i ∈ ys, rep i ∈ lost P n m own i) ∧
        ys.Pairwise (fun i j => ¬edge P n m rep i j) from
    go ids.length ids (Nat.le_refl _) (fun _ h => h) blk.unique
  intro fuel
  induction fuel with
  | zero =>
    intro js le _ _
    have e : js = [] := length_eq_zero_iff.mp (by omega)
    subst js
    exact ⟨fun _ => 0, [], by simp⟩
  | succ fuel ih =>
    intro js le sub nd
    by_cases empty : js = []
    · subst js
      exact ⟨fun _ => 0, [], by simp⟩
    have part : Blocks js own n :=
      ⟨nd, fun i hi => blk.distinct i (sub hi), fun i hi => blk.inside i (sub hi),
        fun i hi j hj => blk.apart i (sub hi) j (sub hj)⟩
    have part_ok : Solves P js own n := fun x hx i hi => ok x hx i (sub hi)
    obtain ⟨i, hi, a, ha, unread⟩ :=
      unread_bit part part_ok big empty (fun j hj => short j (sub hj))
    obtain ⟨r, ys, perm, hidden, pair⟩ :=
      ih (js.erase i) (by rw [length_erase_of_mem hi]; omega)
        (fun _ h => sub (mem_of_mem_erase h)) (nd.erase i)
    let rep := fun j => if j = i then a else r j
    have back : ∀ j ∈ ys, rep j = r j := by
      intro j hj
      exact ite_eq_right (nd.mem_erase_iff.mp (perm.subset hj)).1
    have tail : ys ++ [i] ~ js :=
      (perm.append_right [i]).trans (perm_append_comm.trans (perm_cons_erase hi).symm)
    refine ⟨rep, ys ++ [i], tail, ?_, ?_⟩
    · intro j hj
      rcases mem_append.mp hj with left | right
      · rw [back j left]
        exact hidden j left
      · rw [mem_singleton.mp right]
        simpa [rep] using ha
    · refine pairwise_append.mpr ⟨?_, by simp, ?_⟩
      · apply pair.imp_of_mem
        intro j k _ hk h e
        apply h
        exact ⟨e.1, by rw [← back k hk]; exact e.2⟩
      · intro j hj k hk e
        apply unread j (mem_of_mem_erase (perm.subset hj))
        have read := e.2
        rw [mem_singleton.mp hk] at read
        simpa [rep] using read

theorem short_bound {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n)
    (big : Large P n m)
    (short : ∀ i ∈ ids, (P.localD i).gates.length < (own i).length ∧
        0 < (lost P n m own i).length) :
    ids.length ≤ P.out.length := by
  obtain ⟨rep, ys, perm, hidden, pair⟩ := short_order blk ok big short
  rw [← perm.length_eq]
  exact order_bound blk ok big perm.subset hidden (perm.symm.nodup blk.unique) pair

/-- No omission assumption is made. The number of private circuits with
    fewer than n_i - 1 gates is bounded by the number of shared wires. -/
theorem small_bound {P : Plan V} {n : Nat} {own : V → List Nat} {ids : List V}
    (blk : Blocks ids own n) (ok : Solves P ids own n) :
    (ids.filter fun i => decide ((P.localD i).gates.length + 1 < (own i).length)).length
      ≤ P.out.length := by
  obtain ⟨m, _, big⟩ := large_exists P n
  let js := ids.filter fun i => decide ((P.localD i).gates.length + 1 < (own i).length)
  have sub : js ⊆ ids := filter_sublist.subset
  have part : Blocks js own n :=
    ⟨blk.unique.sublist filter_sublist, fun i hi => blk.distinct i (sub hi),
      fun i hi => blk.inside i (sub hi), fun i hi j hj => blk.apart i (sub hi) j (sub hj)⟩
  have part_ok : Solves P js own n := fun x hx i hi => ok x hx i (sub hi)
  apply short_bound part part_ok big
  intro i hi
  have h : (P.localD i).gates.length + 1 < (own i).length :=
    of_decide_eq_true (mem_filter.mp hi).2
  have d := one_decoder part part_ok big hi
  constructor <;> omega

/-- Semantic dependence on the shared port. Witnesses are full inputs
    and two port values, before imposing the encoder constraint. -/
def Uses (P : Plan V) (i : V) : Prop :=
  ∃ x u v, eval (P.localD i) x u ≠ eval (P.localD i) x v

theorem uses_lost {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) {i : V} (hi : i ∈ ids)
    (use : Uses P i) (short : (P.localD i).gates.length < (own i).length) :
    0 < (lost P n m own i).length := by
  apply Classical.byContradiction
  intro no
  have ess : ∀ a ∈ own i, Depends (P.localD i) a := by
    intro a ha
    have rd : Reads P n m i a := Classical.byContradiction
      (fun miss => no (length_pos_of_mem (lost_mem.mpr ⟨ha,miss⟩)))
    obtain ⟨x, _, diff⟩ := rd
    exact ⟨x,m,diff⟩
  exact Nat.not_le.mpr short (Bank.private_bound _ _ (blk.distinct i hi) ess use)

/-- Even with n_i - 1 private gates, using the message costs one live
    port and hence forces an omission. -/
theorem small_using_bound {P : Plan V} {n : Nat} {own : V → List Nat} {ids : List V}
    (blk : Blocks ids own n) (ok : Solves P ids own n) :
    (ids.filter fun i => decide (Uses P i ∧ (P.localD i).gates.length < (own i).length)).length
      ≤ P.out.length := by
  obtain ⟨m, _, big⟩ := large_exists P n
  let js := ids.filter fun i => decide (Uses P i ∧ (P.localD i).gates.length < (own i).length)
  have sub : js ⊆ ids := filter_sublist.subset
  have part : Blocks js own n :=
    ⟨blk.unique.sublist filter_sublist, fun i hi => blk.distinct i (sub hi),
      fun i hi => blk.inside i (sub hi), fun i hi j hj => blk.apart i (sub hi) j (sub hj)⟩
  have part_ok : Solves P js own n := fun x hx i hi => ok x hx i (sub hi)
  apply short_bound part part_ok big
  intro i hi
  obtain ⟨use, short⟩ : Uses P i ∧ (P.localD i).gates.length < (own i).length :=
    of_decide_eq_true (mem_filter.mp hi).2
  exact ⟨short, uses_lost part hi use short⟩

/-- For nonempty blocks, if every private decoder uses a message and
    has at most n_i - 1 gates then at least one shared bit per site is needed. -/
theorem all_using_bound {P : Plan V} {n : Nat} {own : V → List Nat} {ids : List V}
    (blk : Blocks ids own n) (ok : Solves P ids own n)
    (pos : ∀ i ∈ ids, 0 < (own i).length)
    (use : ∀ i ∈ ids, Uses P i)
    (short : ∀ i ∈ ids, (P.localD i).gates.length ≤ (own i).length - 1) :
    ids.length ≤ P.out.length := by
  obtain ⟨m, _, big⟩ := large_exists P n
  apply short_bound blk ok big
  intro i hi
  have lt : (P.localD i).gates.length < (own i).length := by
    have := pos i hi
    have := short i hi
    omega
  exact ⟨lt, uses_lost blk hi (use i hi) lt⟩

end
end Cut
