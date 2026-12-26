import Essential

/- Weighted gate accounting for arbitrary disjoint Boolean targets.
   The omission test is uniform in the shared message. In particular
   a data input with no wire entering a decoder passes this test. -/
namespace Essential
open List HalfFamily Cone Cut GatePartition
variable {V : Type}
noncomputable section
open scoped Classical

def observed (P : Plan V) (i : V) (a : Nat) : Bool :=
  decide (Depends (P.localD i) a)

/-- The hidden inputs are omitted for every message, uniformly.
    This is a semantic condition implying no syntactic restriction. -/
def hidden (P : Plan V) (own : V → List Nat) (i : V) :=
  (own i).filter fun a => !(observed P i a)

theorem hidden_mem {P : Plan V} {own : V → List Nat} {i : V} {a : Nat} :
    a ∈ hidden P own i ↔ a ∈ own i ∧ ¬ Depends (P.localD i) a := by
  simp [hidden, observed]

/-- Every hidden bit must affect the bank. Its owner must actually use
    some message value. The input witnessing this may depend on the bit. -/
theorem required {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (goal : Targets ids own n f) (ok : Correct P ids n f)
    {i : V} (hi : i ∈ ids) {a : Nat} (ha : a ∈ hidden P own i) :
    (∃ x, enc P (Cone.flip x a) ≠ enc P x) ∧ Uses P i := by
  obtain ⟨mem,miss⟩ := hidden_mem.mp ha
  obtain ⟨x,hx,diff⟩ := goal.sensitive i hi a mem
  have hy : Cone.flip x a ∈ cube n :=
    (cube_mem _ _).mpr ((flip_length x a).trans ((cube_mem _ _).mp hx))
  have fixed : eval (P.localD i) (Cone.flip x a) (enc P x) =
      eval (P.localD i) x (enc P x) :=
    Classical.byContradiction fun ne => miss ⟨x,enc P x,ne⟩
  have use : eval (P.localD i) (Cone.flip x a) (enc P (Cone.flip x a)) ≠
      eval (P.localD i) (Cone.flip x a) (enc P x) := by
    rw [ok _ hy i hi, fixed, ok _ hx i hi]
    exact diff
  exact ⟨⟨x,fun eq => use (congrArg _ eq)⟩,⟨_,_,_,use⟩⟩

theorem bank_cost {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f) :
    (ids.flatMap (hidden P own)).length ≤ P.gates.length + P.out.length := by
  apply Bank.bank _ _ _ (flat_unique blk _ (fun _ _ => filter_sublist))
  intro a ha
  obtain ⟨i,hi,mem⟩ := mem_flatMap.mp ha
  exact (required goal ok hi mem).1

def readers (P : Plan V) (ids : List V) (a : Nat) :=
  (ids.filter fun i => observed P i a).length

private theorem double_count (P : Plan V) (ids : List V) (s : List Nat) :
    (s.map (readers P ids)).sum =
    (ids.map fun i => (s.filter (observed P i)).length).sum := by
  induction ids with
  | nil => induction s <;> simp_all [readers]
  | cons i ids ih =>
    rw [map_cons, sum_cons, ← ih]
    clear ih
    induction s with
    | nil => simp
    | cons a s h =>
      rw [map_cons,sum_cons,h,map_cons,sum_cons]
      unfold readers
      cases e : observed P i a <;> simp [e] <;> omega

theorem decoder_cost {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f) {i : V} (hi : i ∈ ids)
    (has : 0 < (hidden P own i).length) :
    (own i).length + ((ids.flatMap (hidden P own)).filter (observed P i)).length ≤
      (P.localD i).gates.length + (hidden P own i).length := by
  let self := (own i).filter (observed P i)
  let other := (ids.flatMap (hidden P own)).filter (observed P i)
  have nd : (self ++ other).Nodup := by
    have all := flat_unique blk (hidden P own) (fun _ _ => filter_sublist)
    refine nodup_append.mpr ⟨(blk.distinct i hi).sublist filter_sublist,all.sublist filter_sublist,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨j,hj,h⟩ := mem_flatMap.mp (mem_filter.mp hb).1
    by_cases e : i = j
    · subst j
      exact (hidden_mem.mp h).2 (of_decide_eq_true (mem_filter.mp ha).2)
    · exact blk.apart i hi j hj e a (hidden_mem.mp h).1 (mem_filter.mp ha).1
  have ess : ∀ a ∈ self ++ other, Depends (P.localD i) a := by
    intro a ha
    have read : observed P i a = true := (mem_append.mp ha).elim
      (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
    exact of_decide_eq_true read
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp has)
  have count := Bank.private_bound _ _ nd ess (required goal ok hi ha).2
  have join : self.length + (hidden P own i).length = (own i).length :=
    Sharing.complement_count _ _
  rw [length_append] at count
  change _ + other.length ≤ _
  omega

theorem accounting {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f) (has : ∀ i ∈ ids, 0 < (hidden P own i).length) :
    (ids.flatMap own).length + ((ids.flatMap (hidden P own)).map (readers P ids)).sum ≤
      cost P ids + P.out.length := by
  have go : ∀ js : List V, js ⊆ ids →
      (js.flatMap own).length +
        (js.map fun i => ((ids.flatMap (hidden P own)).filter (observed P i)).length).sum ≤
        (js.map fun i => (P.localD i).gates.length).sum + (js.flatMap (hidden P own)).length := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
      intro sub
      obtain ⟨hj,tail⟩ := cons_subset.mp sub
      have now := decoder_cost blk goal ok hj (has j hj)
      have rest := ih tail
      rw [flatMap_cons,flatMap_cons,length_append,length_append,map_cons,map_cons,sum_cons,sum_cons]
      omega
  rw [double_count]
  have first := bank_cost blk goal ok
  have second := go ids (fun _ h => h)
  unfold cost
  omega

/-- Heterogeneous block lower bound. The partition may depend on the
    circuit. The weights may be any positive lower bounds on hidden bits. -/
theorem lower {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} {t : V → Nat} (blk : Blocks ids own n)
    (goal : Targets ids own n f) (ok : Correct P ids n f)
    (pos : ∀ i ∈ ids, 0 < t i)
    (miss : ∀ i ∈ ids, t i ≤ (hidden P own i).length) :
    ∃ parts : List (List V), parts.flatten.Perm ids ∧ parts.length ≤ P.out.length ∧
      (∀ g ∈ parts, g ≠ []) ∧
      (ids.flatMap own).length + price t parts ≤ cost P ids + P.out.length := by
  have has : ∀ i ∈ ids, 0 < (hidden P own i).length :=
    fun i hi => Nat.lt_of_lt_of_le (pos i hi) (miss i hi)
  obtain ⟨rep,choose⟩ := Classical.axiomOfChoice
    (fun j => Cut.min_item (readers P ids) (hidden P own j))
  let R := fun i j => i ≠ j ∧ Depends (P.localD i) (rep j)
  have order : ∀ s : List V, s ⊆ ids → s.Nodup →
      s.Pairwise (fun i j => ¬ R i j) → s.length ≤ P.out.length := by
    intro s sub nd ord
    refine Essential.order_bound (rep := rep) blk goal ok sub nd ?_ ?_
    · intro i hi
      exact hidden_mem.mp ((choose i).1 (length_pos_iff.mp (has i (sub hi))))
    · have diff : s.Pairwise (fun i j => i ≠ j) := nd
      exact (diff.and ord).imp (fun h d => h.2 ⟨h.1,d⟩)
  obtain ⟨parts,pr,len,ne,group⟩ := GatePartition.groups R ids blk.unique
    (fun _ h => h.1 rfl) P.out.length order
  let fee := fun i => readers P ids (rep i)
  have reach : ∀ g ∈ parts, ∀ i ∈ g, g.length-1 ≤ fee i := by
    intro g hg i hi
    apply Nat.le_trans (group g hg i hi)
    apply Sharing.shrink
    intro j _ h
    exact decide_eq_true (show R j i from of_decide_eq_true h).2
  have upper : ∀ js : List V, js ⊆ ids →
      (js.map fun i => t i * fee i).sum ≤
      ((js.flatMap (hidden P own)).map (readers P ids)).sum := by
    intro js
    induction js with
    | nil => simp
    | cons i js ih =>
      intro sub
      obtain ⟨hi,tail⟩ := cons_subset.mp sub
      rw [map_cons,sum_cons,flatMap_cons,map_append,sum_append]
      apply Nat.add_le_add _ (ih tail)
      exact Nat.le_trans (Nat.mul_le_mul_right (fee i) (miss i hi))
        (GateTuran.sum_min _ _ _ (choose i).2)
  have a := GatePartition.sum_price t fee parts reach
  rw [(pr.map _).sum_nat] at a
  have charge := Nat.le_trans a (upper ids (fun _ h => h))
  exact ⟨parts,pr,len,ne,Nat.le_trans (Nat.add_le_add_left charge _) (accounting blk goal ok has)⟩

end
end Essential
