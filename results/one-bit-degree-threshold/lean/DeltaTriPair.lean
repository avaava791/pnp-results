import DeltaTriBase
import DeltaTriThree
import DeltaTriLift

namespace DeltaTri
open Cone DeltaSpec HalfFamily DeltaDescent LiftMap DeltaDegree

/-- Every two omitted multipliers require the full direct cost.
    This predicate is the remaining lower-bound question. -/
def PairBound (n : Nat) : Prop :=
  ∀ i j, Free n i → Free n j → i < j → ∀ C, Encodes C n i j → 3*n-1 ≤ C.gates.length

theorem two : PairBound 2 := by
  intro i j hi hj ij C ok
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩ : i=0 ∧ j=2 := by omega
  apply base
  intro x y a b e
  have r := ok x y (by
    intro l hl h0 h2
    obtain rfl|rfl : l=1 ∨ l=3 := by omega
    · exact a
    · exact b) e
  simpa [goal,sums,term] using r

theorem exact_size {n : Nat} (hn : 2 ≤ n) (bound : PairBound n) :
    TailMin.solo (2*n) (fn n) = 3*n-1 := by
  obtain ⟨C,len,v⟩ := TailMin.solo_optimal (2*n) (fn n)
  refine Nat.le_antisymm (upper n (by omega)) ?_
  rw [← len]
  apply bound 0 2 (by unfold Free;omega) (by unfold Free;omega) (by decide)
  intro x y _ h
  rw [← project,← project,← v _ (DeltaCore.inside _ _),← v _ (DeltaCore.inside _ _)]
  exact h

theorem two_size : TailMin.solo 4 (fn 2) = 5 := exact_size (by decide) two

theorem valid (n : Nat) : (markers n).Nodup ∧ ∀ i ∈ markers n, Free n i := by
  constructor
  · unfold markers
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (by omega)) List.nodup_range
  intro i h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp ha
  unfold Free
  omega

theorem robust_pair {n : Nat} {V : Nat → Bool} (bound : PairBound n) (two : 2 ≤ (miss (markers n) V).length) :
    Robust (2*n) (3*n-1) (fn n) V := by
  obtain ⟨nd,v⟩ := valid n
  have d : (miss (markers n) V).Nodup := nd.filter _
  obtain ⟨i,j,ne,hi,hj⟩ : ∃ i j, i ≠ j ∧ i ∈ miss (markers n) V ∧ j ∈ miss (markers n) V := by
    generalize miss (markers n) V = l at two d ⊢
    match l with
    | [] => simp at two
    | [_] => simp at two
    | i::j::s =>
      exact ⟨i,j,fun eq => (List.nodup_cons.mp d).1 (by simp [eq]),by simp,by simp⟩
  obtain ⟨ui,vi⟩ := List.mem_filter.mp hi
  obtain ⟨uj,vj⟩ := List.mem_filter.mp hj
  simp only [Bool.not_eq_true'] at vi vj
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact robust (v i ui) (v j uj) h vi vj (bound _ _ (v i ui) (v j uj) h)
  · exact robust (v j uj) (v i ui) h vj vi (bound _ _ (v j uj) (v i ui) h)



theorem of_pairs (hyp : ∀ n, 3 ≤ n → PairBound n) : Core fn :=
  ⟨fun n hn _ h => robust_pair (hyp n hn) h, fun n hn => upper n (by omega),
    fun n _ => degree n⟩

theorem reduced (hyp : ∀ n, 3 ≤ n → PairBound n) (H : Nat) (pos : 1 ≤ H) :
    ∃ d, Optimal H d ∧ d ≤ MaxAffine.rate H ∧ MaxAffine.rate H ≤ H ∧
      (H-d)*(H-d+4) ≤ 8*H := bounds (of_pairs hyp) H pos

theorem reduced_limit (hyp : ∀ n, 3 ≤ n → PairBound n) (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, Optimal H d ∧ d ≤ H ∧ j*(H-d) < H :=
  limit (of_pairs hyp) j

end DeltaTri

