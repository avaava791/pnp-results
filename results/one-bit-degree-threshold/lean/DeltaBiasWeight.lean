import DeltaBiasPair
import DeltaProfile
import DeltaVisibility

namespace DeltaBias
open List DeltaDescent DeltaBalanced LiftWeight DeltaExpand DeltaCone
open TailMin (solo fee)

/-- The last position, unlike the final coefficient of a triple, is
    the second offset. Give it the next multiplier's block. -/
def weights (n q r i : Nat) :=
  if i = 3*n+1 then block q r (3*(n+1)) else block q r i

private theorem append (n : Nat) (w : Nat → Nat) :
    total (n+2) w = total n w + w n + w (n+1) := by
  simp only [total,range_succ,map_append,sum_append,map_cons,map_nil,sum_cons,
    sum_nil,Nat.add_zero]

private theorem counts (n q r : Nat) :
    total (3*n+2) (weights n q r) =
      total (3*n) (block q r) + block q r (3*n) + block q r (3*(n+1)) := by
  rw [append]
  have e : total (3*n) (weights n q r) = total (3*n) (block q r) := by
    unfold total
    congr 1
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [weights,show i ≠ 3*n+1 by omega]
  rw [e]
  simp [weights]

private theorem paid (n q r : Nat) (V : Nat → Bool) :
    cost (3*n+2) (weights n q r) V = cost (3*n) (block q r) V +
      (if V (3*n) then block q r (3*n) else 0) +
      (if V (3*n+1) then block q r (3*(n+1)) else 0) := by
  have eq : cost (3*n) (weights n q r) V = cost (3*n) (block q r) V := by
    unfold cost total
    congr 1
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [weights,show i ≠ 3*n+1 by omega]
  unfold cost at eq ⊢
  rw [append,eq]
  simp [weights]

theorem hidden_bound (n q r : Nat) (hq : 4 ≤ q) (V : Nat → Bool) :
    total (3*n+2) (weights n q r) ≤ cost (3*n+2) (weights n q r) V +
      2*n + (q-2)*(miss (heavy n) V).length := by
  have base := hidden n q r hq V
  have cap (i : Nat) : block q r (3*i) ≤ q-2 := by rw [leading];split <;> omega
  have a := cap n
  have b := cap (n+1)
  have step : miss (heavy n) V = miss (DeltaCore.all n) V ++
      (if V (3*n) then [] else [3*n]) ++ (if V (3*n+1) then [] else [3*n+1]) := by
    unfold miss heavy
    cases h : V (3*n) <;> cases k : V (3*n+1) <;> simp [filter_append,h,k]
  rw [counts,paid,step,length_append,length_append,Nat.mul_add (q-2),Nat.mul_add (q-2)]
  cases V (3*n) <;> cases V (3*n+1) <;>
    simp only [ite_true,Bool.false_eq_true,ite_false,length_nil,length_cons,
      Nat.mul_zero] <;> omega

def w (H e : Nat) := weights e ((H+6)/(e+2)) ((H+6)%(e+2))
def required (H e : Nat) := H+3-3*e-(H+6)/(e+2)
def saving (H e : Nat) := 3*e+(H+6)/(e+2)-3

variable {H e : Nat}

theorem div_lower (room : 4*e+2 ≤ H) : 4 ≤ (H+6)/(e+2) :=
  (Nat.le_div_iff_mul_le (by omega : 0 < e+2)).mpr (by omega)

theorem size (room : 4*e+2 ≤ H) : total (3*e+2) (w H e) = 3*e+2+(H-(4*e+1)) := by
  have hq := div_lower room
  have div := Nat.mod_add_div (H+6) (e+2)
  rw [Nat.mul_comm (e+2),Nat.mul_add] at div
  have r := Nat.mod_lt (H+6) (by omega : 0 < e+2)
  have p := Nat.mul_le_mul_right e hq
  unfold w
  rw [counts,mass,leading,leading,Nat.sub_mul]
  split <;> split <;> omega

theorem positive (room : 4*e+2 ≤ H) : ∀ i < 3*e+2, 1 ≤ w H e i := by
  have hq := div_lower room
  intro i _
  unfold w weights block
  split <;> split <;> omega

theorem range (room : 4*e+2 ≤ H) :
    0 < required H e ∧ required H e + saving H e = H := by
  have hq := div_lower room
  have le := Nat.div_mul_le_self (H+6) (e+2)
  rw [Nat.mul_add] at le
  have p := Nat.mul_le_mul_right e hq
  unfold required saving
  omega

theorem pay (room : 4*e+2 ≤ H) (V : Nat → Bool) (low : cost (3*e+2) (w H e) V < required H e) :
    LiftMap.Robust (3*e+2) (4*e+1) (fn e) V := by
  apply robust_pair
  apply Nat.le_of_not_gt
  intro small
  have a := hidden_bound e _ ((H+6)%(e+2)) (div_lower room) V
  rw [← w,size room] at a
  have cap := Nat.mul_le_mul_left ((H+6)/(e+2)-2)
    (show (miss (heavy e) V).length ≤ 1 by omega)
  rw [Nat.mul_one] at cap
  have hq := div_lower room
  unfold required at low
  omega

theorem exists_path (room : 4*e+2 ≤ H) :
    ∃ P, Path (3*e+2) (H-(4*e+1)) (w H e) P :=
  DeltaExpand.exists_path (positive room) (size room)

/-- Every order of splitting the prescribed blocks works. The third
    conclusion records the visibility lower bound separately. -/
theorem construction (room : 4*e+2 ≤ H) {P : HalfFamily.Bits → HalfFamily.Bits}
    (path : Path (3*e+2) (H-(4*e+1)) (w H e) P) :
    let f := fun x => fn e (P x)
    Essential (H+1-e) f ∧ Hard (H+1-e) H (required H e) f ∧
      DeltaVisibility.Requires (H+1-e) H (required H e) f := by
  obtain ⟨pos,all⟩ := range room
  have c := DeltaExpand.family path (by omega : 0 < 4*e+1) (fn e) (upper e)
    (pay room) pos (by omega)
  have rb := transfer path (by omega : 0 < 4*e+1) (fn e) (pay room)
  have total : 4*e+1+(H-(4*e+1)) = H := by omega
  have n : 3*e+2+(H-(4*e+1)) = H+1-e := by omega
  rw [total,n] at c rb
  refine ⟨DeltaProfile.essential (rb _ ?_),c,DeltaVisibility.of_robust rb⟩
  have none (xs : List Nat) : xs.filter (fun _ => false) = [] :=
    eq_nil_iff_forall_not_mem.mpr fun j h => Bool.false_ne_true (mem_filter.mp h).2
  rw [LiftWeight.count,none,length_nil]
  exact pos

theorem family (room : 4*e+2 ≤ H) :
    ∃ F, Essential (H+1-e) F ∧ Hard (H+1-e) H (required H e) F ∧
      DeltaVisibility.Requires (H+1-e) H (required H e) F := by
  obtain ⟨_,path⟩ := exists_path room
  exact ⟨_,construction room path⟩

end DeltaBias
