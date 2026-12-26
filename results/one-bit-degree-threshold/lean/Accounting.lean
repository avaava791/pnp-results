import Plan
namespace Cut
open List HalfFamily Cone
variable {V : Type}
noncomputable section
open scoped Classical

def active (P : Plan V) (n : Nat) (m : Bits) (own : V → List Nat) (ids : List V) :=
  ids.filter fun i => decide (0 < (lost P n m own i).length)

def load (P : Plan V) (n : Nat) (m : Bits) (ids : List V) (a : Nat) :=
  (ids.filter fun i => sees P n m i a).length

/-- Each private decoder pays once for every distinct data bit read
at the frozen message. Missing even one own bit also activates a port. -/
theorem one_decoder {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m)
    {i : V} (hi : i ∈ ids) :
    (own i).length + ((ids.flatMap (lost P n m own)).filter (sees P n m i)).length +
      (if 0 < (lost P n m own i).length then 1 else 0) ≤
      (P.localD i).gates.length + 1 + (lost P n m own i).length := by
  let ownRead := (own i).filter (sees P n m i)
  let others := (ids.flatMap (lost P n m own)).filter (sees P n m i)
  let seen := ownRead ++ others
  have nd : seen.Nodup := by
    have all := flat_unique blk (lost P n m own) (fun _ _ => filter_sublist)
    refine nodup_append.mpr ⟨(blk.distinct i hi).sublist filter_sublist,all.sublist filter_sublist,?_⟩
    intro a ha b hb e
    subst b
    obtain ⟨j,hj,h⟩ := mem_flatMap.mp (mem_filter.mp hb).1
    by_cases eq : i = j
    · subst j
      exact (lost_mem.mp h).2 (of_decide_eq_true (mem_filter.mp ha).2)
    · exact blk.apart i hi j hj eq a (lost_mem.mp h).1 (mem_filter.mp ha).1
  have ess : ∀ a ∈ seen, Depends (P.localD i) a := by
    intro a ha
    have g : sees P n m i a = true := (mem_append.mp ha).elim
      (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
    obtain ⟨x,_,d⟩ := (show Reads P n m i a from of_decide_eq_true g)
    exact ⟨x,m,d⟩
  have count : ownRead.length + (lost P n m own i).length = (own i).length :=
    Sharing.complement_count _ _
  have len : seen.length = ownRead.length + others.length := length_append
  change (own i).length + others.length + _ ≤ _
  split
  · rename_i pos
    obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp pos)
    have c := Bank.private_bound _ seen nd ess (required_wire blk ok big hi ha).2
    omega
  · have c := Cone.bound _ seen nd ess
    omega

theorem total_load (P : Plan V) (n : Nat) (m : Bits) (ids : List V) (s : List Nat) :
    (s.map (load P n m ids)).sum =
      (ids.map (fun i => (s.filter (sees P n m i)).length)).sum := by
  induction ids with
  | nil => induction s <;> simp_all [load]
  | cons i ids ih =>
    rw [map_cons,sum_cons,← ih]
    clear ih
    induction s with
    | nil => simp
    | cons a s h =>
      rw [map_cons,sum_cons,h,map_cons,sum_cons]
      unfold load
      cases e : sees P n m i a <;> simp [e] <;> omega

theorem sum_charge {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m)
    (js : List V) (sub : js ⊆ ids) :
    (js.flatMap own).length +
    (js.map (fun i => ((ids.flatMap (lost P n m own)).filter (sees P n m i)).length)).sum +
    (active P n m own js).length ≤ cost P js - P.gates.length +
      js.length + (js.flatMap (lost P n m own)).length := by
  unfold cost active
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj,tail⟩ := cons_subset.mp sub
    have e := one_decoder blk ok big hj
    have r := ih tail
    rw [flatMap_cons,flatMap_cons,length_append,length_append,map_cons,map_cons,
      sum_cons,sum_cons,length_cons,filter_cons]
    split
    · rename_i good
      have g := of_decide_eq_true good
      rw [length_cons]
      rw [ite_eq_left g] at e
      omega
    · rename_i no
      have g : ¬ 0 < (lost P n m own j).length := fun a => no (decide_eq_true a)
      rw [ite_eq_right g] at e
      omega

theorem accounting {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m) :
    (ids.flatMap own).length +
      ((ids.flatMap (lost P n m own)).map (load P n m ids)).sum +
      (active P n m own ids).length ≤ cost P ids + P.out.length + ids.length := by
  rw [total_load]
  have a := bank_lower blk ok big
  have b := sum_charge blk ok big ids (fun _ h => h)
  unfold cost at *
  omega

end
end Cut
