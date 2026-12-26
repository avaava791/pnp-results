import DeltaMixedRoute
import DeltaBiasRegular

namespace DeltaBias
open Cone HalfFamily DeltaCore DeltaDescent LiftMap

/-- The two missed coordinates can be any two multipliers, a multiplier
    and an offset, or both offsets. The decoder outside them is free. -/
theorem lower {n i j : Nat} (hi : Free n i) (hj : Free n j) (ij : i < j)
    (C : Circuit) (ok : Encodes C n i j) : 4*n+1 ≤ C.gates.length := by
  unfold Free at hi hj
  by_cases a : i < 3*n
  · obtain ⟨k,hk,rfl⟩ : ∃ k < n, i = 3*k := ⟨i/3,by omega,by omega⟩
    by_cases b : j < 3*n
    · obtain ⟨l,hl,rfl⟩ : ∃ l < n, j = 3*l := ⟨j/3,by omega,by omega⟩
      exact regular (by omega) hl ok
    exact mixed hk (by omega) ok
  have e : i = 3*n := by omega
  have f : j = 3*n+1 := by omega
  rw [e,f] at ok
  exact offsets ok

theorem exact_size (n : Nat) : TailMin.solo (3*n+2) (fn n) = 4*n+1 := by
  obtain ⟨C,len,v⟩ := TailMin.solo_optimal (3*n+2) (fn n)
  refine Nat.le_antisymm (upper n) ?_
  rw [← len]
  apply offsets
  intro x y _ h
  rw [← project,← project,← v _ (inside _ _),← v _ (inside _ _)]
  exact h

def heavy (n : Nat) := DeltaCore.all n ++ [3*n,3*n+1]

private theorem valid (n : Nat) :
    (heavy n).Nodup ∧ ∀ i ∈ heavy n, Free n i := by
  obtain ⟨⟨nd,v⟩,_⟩ := DeltaCore.init n
  constructor
  · rw [heavy,List.nodup_append]
    refine ⟨nd,by simp,?_⟩
    intro i hi k hk
    obtain ⟨u,hu,rfl⟩ := v i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    omega
  · intro i hi
    unfold Free
    rcases List.mem_append.mp hi with h|h
    · obtain ⟨u,hu,rfl⟩ := v i h;omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega

theorem robust_pair {n : Nat} {V : Nat → Bool} (two : 2 ≤ (miss (heavy n) V).length) :
    Robust (3*n+2) (4*n+1) (fn n) V := by
  obtain ⟨nd,v⟩ := valid n
  have d : (miss (heavy n) V).Nodup := nd.filter _
  obtain ⟨i,j,ne,hi,hj⟩ : ∃ i j, i ≠ j ∧ i ∈ miss (heavy n) V ∧ j ∈ miss (heavy n) V := by
    generalize miss (heavy n) V = l at two d ⊢
    match l with
    | [] => simp at two
    | [_] => simp at two
    | i::j::s =>
      exact ⟨i,j,fun eq => (List.nodup_cons.mp d).1 (by simp [eq]),by simp,by simp⟩
  obtain ⟨ui,vi⟩ := List.mem_filter.mp hi
  obtain ⟨uj,vj⟩ := List.mem_filter.mp hj
  simp only [Bool.not_eq_true'] at vi vj
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact robust (v i ui) (v j uj) h vi vj (lower (v i ui) (v j uj) h)
  · exact robust (v j uj) (v i ui) h vj vi (lower (v j uj) (v i ui) h)

end DeltaBias
