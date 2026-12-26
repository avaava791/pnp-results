import Readers

namespace Cut
open List HalfFamily GatePartition
variable {V : Type}
noncomputable section
open scoped Classical

def groupsOf (ids : List V) (b : Nat) (parts : List (List V)) :=
  parts.flatten.Perm ids ∧ parts.length = b ∧ ∀ g ∈ parts, g ≠ []

/-- A bound for every cut. Only outputs with missing inputs are
partitioned. The number of such outputs is computed, not assumed. -/
theorem cut_bound_at {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m) :
    ∃ parts : List (List V), parts.flatten.Perm (active P n m own ids) ∧
      parts.length ≤ P.out.length ∧ (∀ g ∈ parts, g ≠ []) ∧
      (ids.flatMap own).length + price (fun i => (lost P n m own i).length) parts +
        (active P n m own ids).length ≤ cost P ids + P.out.length + ids.length := by
  obtain ⟨z,pr,len,ne,lo⟩ := partition_charge blk ok big
  have a := accounting blk ok big
  exact ⟨z,pr,len,ne,by omega⟩

theorem cut_bound {P : Plan V} {n : Nat} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) :
    ∃ m ∈ cube P.out.length, Large P n m ∧
      ∃ parts : List (List V), parts.flatten.Perm (active P n m own ids) ∧
        parts.length ≤ P.out.length ∧ (∀ g ∈ parts, g ≠ []) ∧
        (ids.flatMap own).length + price (fun i => (lost P n m own i).length) parts +
          (active P n m own ids).length ≤ cost P ids + P.out.length + ids.length := by
  obtain ⟨m,hm,h⟩ := large_exists P n
  exact ⟨m,hm,h,cut_bound_at blk ok h⟩

theorem price_mono (u v : V → Nat) (ps : List (List V))
    (h : ∀ i ∈ ps.flatten, u i ≤ v i) : price u ps ≤ price v ps := by
  apply Sharing.sum_mono
  intro g hg
  apply Nat.mul_le_mul_left
  exact Sharing.sum_mono _ _ _ fun i hi => h _ (mem_flatten.mpr ⟨g,hg,hi⟩)

def Fits (P : Plan V) (n : Nat) (ids : List V) (own : V → List Nat) (t : V → Nat) (b : Nat) :=
  P.out.length = b ∧ Solves P ids own n ∧
    ∃ m ∈ cube b, Large P n m ∧ ∀ i ∈ ids, t i ≤ (lost P n m own i).length

/-- A single message with probability strictly greater than 2^(-b-1)
under uniform input suffices. Its frozen decoder must be insensitive on
the full cube, not just on that message's preimage. -/
theorem lower {P : Plan V} {n b : Nat} {own : V → List Nat} {t : V → Nat}
    {ids : List V} (blk : Blocks ids own n) (pos : ∀ i ∈ ids, 0 < t i)
    (valid : Fits P n ids own t b) :
    ∃ parts : List (List V), parts.flatten.Perm ids ∧ parts.length ≤ b ∧
      (∀ g ∈ parts, g ≠ []) ∧ (ids.flatMap own).length + price t parts ≤ cost P ids + b := by
  obtain ⟨rfl,ok,m,_,big,miss⟩ := valid
  have all : active P n m own ids = ids :=
    filter_eq_self.mpr (fun i hi => decide_eq_true (Nat.lt_of_lt_of_le (pos i hi) (miss i hi)))
  obtain ⟨z,pr,len,ne,ineq⟩ := cut_bound_at blk ok big
  rw [all] at pr ineq
  have g := price_mono t (fun i => (lost P n m own i).length) z (fun i hi => miss i (pr.subset hi))
  exact ⟨z,pr,len,ne,by omega⟩

end
end Cut
