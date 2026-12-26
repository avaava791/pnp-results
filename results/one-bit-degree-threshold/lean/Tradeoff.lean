import SharedRange
import Interference

namespace Joint
open List HalfFamily Cone Cut Ports Front
variable {V : Type} {n d g h b : Nat} {u v : List Nat} {ids : List V}
  {leaf : V → Nat}

theorem one_iff (s : Setting ids n d u v leaf) (many : DistinctLeaves ids leaf)
    (pos : 1 ≤ g) :
    Can ids n (task u v leaf) 1 (fun _ => g) h ↔
      (if g ≤ d then 2*d-1 else 2*d-g) ≤ h := by
  split
  · rename_i cap
    exact ⟨obstruction s many cap,fun le =>
      Front.relax (SharedRange.small ids n leaf s.hu s.hv s.hd g pos) (Nat.le_refl _) le⟩
  · rename_i over
    obtain ⟨i,hi,_⟩ := many
    exact ⟨fun c => by have b := base s hi c; omega,fun le =>
      Front.relax (SharedRange.large ids n leaf s.hu s.hv s.hd g (by omega)) (Nat.le_refl _) le⟩

theorem two_iff (s : Setting ids n d u v leaf) (ne : ids ≠ [])
    (pos : 1 ≤ g) (ports : 2 ≤ b) :
    Can ids n (task u v leaf) b (fun _ => g) h ↔ 2*d-g ≤ h := by
  obtain ⟨i,hi⟩ := exists_mem_of_ne_nil _ ne
  exact ⟨fun c => by have a := base s hi c;omega,fun le =>
    Front.relax (SharedRange.two ids n leaf s.hu s.hv s.hd g pos) ports le⟩

/-- One or more shared bits, any positive private budget. For distinct
    tags, the first bit has a plateau extending through private size d. -/
theorem profile (s : Setting ids n d u v leaf) (many : DistinctLeaves ids leaf)
    (pos : 1 ≤ g) (ports : 1 ≤ b) :
    costAt ids n (task u v leaf) b (fun _ => g) =
      some (if b = 1 ∧ g ≤ d then 2*d-1 else 2*d-g) := by
  apply (Front.exact _).mpr
  intro k
  by_cases one : b = 1
  · subst b
    simpa using (one_iff (h:=k) s many pos)
  · have nz : ids ≠ [] := by obtain ⟨i,hi,_⟩ := many;exact ne_nil_of_mem hi
    simpa [one] using (two_iff (b:=b) (h:=k) s nz pos (by omega))

theorem single (s : Setting ids n d u v leaf) {i : V} (hi : i ∈ ids) :
    costAt [i] n (task u v leaf) 1 (fun _ => d) = some d := by
  apply (Front.exact _).mpr
  intro k
  have singleS : Setting [i] n d u v leaf :=
    ⟨s.hu,s.hv,s.hd,fun j hj => s.nd j ((show [i] ⊆ ids by simp [hi]) hj),
      fun j hj => s.range j ((show [i] ⊆ ids by simp [hi]) hj)⟩
  exact ⟨fun c => by have a := base singleS mem_cons_self c; omega,
    fun le => Front.relax (SharedUpper.single i n leaf s.hu s.hv s.hd) (Nat.le_refl _) le⟩

/-- Same targets, same private budgets. The joint cost for one port
    strictly exceeds every individual cost, and a second port restores
    the individual optimum. All comparisons are over all circuits. -/
theorem simultaneous (s : Setting ids n d u v leaf) (many : DistinctLeaves ids leaf) :
    (∀ i ∈ ids, costAt [i] n (task u v leaf) 1 (fun _ => d) = some d) ∧
    costAt ids n (task u v leaf) 1 (fun _ => d) = some (2*d-1) ∧
    costAt ids n (task u v leaf) 2 (fun _ => d) = some d ∧ d < 2*d-1 := by
  have pd := s.hd
  have le : 1 ≤ d := by omega
  refine ⟨fun _ hi => single s hi,?_,?_,by omega⟩
  · simpa using profile s many le (Nat.le_refl 1)
  · simpa [show 2*d-d = d by omega] using profile (b:=2) s many le (by decide)

/-- A concrete instantiation with two distinct tags, for any d. -/
def left (d : Nat) := range d
def right (d : Nat) := (range (2*d)).drop d
def tags (d i : Nat) := 2*d + i

theorem family (hd : 2 ≤ d) :
    Setting [0,1] (2*d+2) d (left d) (right d) (tags d) ∧ DistinctLeaves [0,1] (tags d) := by
  have core : left d ++ right d = range (2*d) := by
    have small : d ≤ 2*d := by omega
    have t : (range (2*d)).take d = range d := by
      rw [take_range,Nat.min_eq_left small]
    rw [left,right,← t,take_append_drop]
  have flat : ∀ i, [left d,right d,[tags d i]].flatten = range (2*d) ++ [2*d+i] := by
    intro i
    rw [← core]
    simp [tags]
  refine ⟨⟨by simp [left],by simp [right];omega,hd,?_,?_⟩,0,by simp,1,by simp,by simp [tags]⟩
  · intro i _
    rw [flat]
    refine nodup_append.mpr ⟨nodup_range,by simp,?_⟩
    intro a ha b hb
    rw [mem_singleton.mp hb]
    have := mem_range.mp ha
    omega
  · intro i hi a ha
    rw [flat] at ha
    simp at hi ha
    omega

theorem example_eight :
    let F := task (left 8) (right 8) (tags 8)
    (∀ i ∈ [0,1], costAt [i] 18 F 1 (fun _ => 8) = some 8) ∧
     costAt [0,1] 18 F 1 (fun _ => 8) = some 15 ∧
     costAt [0,1] 18 F 2 (fun _ => 8) = some 8 := by
  obtain ⟨setting,nontrivial⟩ := family (d:=8) (by decide)
  obtain ⟨single,one,two,_⟩ := simultaneous setting nontrivial
  exact ⟨single,one,two⟩

end Joint
