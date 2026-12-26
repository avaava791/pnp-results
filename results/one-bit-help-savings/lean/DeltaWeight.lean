import DeltaDescent

/- Lift only the leading coordinates of the remaining set. All other
   coordinates retain weight one, even those of an earlier stage. -/
namespace DeltaWeight
open List HalfFamily DeltaCore DeltaDescent TailMin LiftMap LiftWeight MaxAffine

variable {n s m : Nat} {S : List Nat} {F : Bits → Bool}

def weights (S : List Nat) (m i : Nat) : Nat := if i ∈ S then m+1 else 1

theorem positive (S : List Nat) (m i : Nat) : 1 ≤ weights S m i := by
  unfold weights; split <;> omega

private theorem sub (hv : Valid n S) : S ⊆ range (3*n) := by
  intro i mi
  obtain ⟨j,hj,rfl⟩ := hv.2 _ mi
  exact mem_range.mpr (by omega)

theorem sum_all (hv : Valid n S) (m : Nat) :
    total (3*n) (weights S m) = 3*n + m*S.length := by
  let p := fun i => decide (i ∈ S)
  have each (xs : List Nat) :
      (xs.map (weights S m)).sum = xs.length + m*(xs.filter p).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [map_cons,sum_cons,ih,length_cons,filter_cons]
      by_cases h : x ∈ S <;> simp [p,h,weights,Nat.mul_succ] <;> omega
  have eq : ((range (3*n)).filter p).length = S.length := by
    apply Nat.le_antisymm
    · exact List.Nodup.length_le_of_subset (nodup_range.filter p) fun _ h => of_decide_eq_true (mem_filter.mp h).2
    · exact hv.1.length_le_of_subset fun i h => mem_filter.mpr ⟨sub hv h,decide_eq_true h⟩
  rw [total,each,eq,length_range]

theorem visible (hv : Valid n S) (m : Nat) (V : Nat → Bool) :
    (m+1)*(S.filter V).length ≤ cost (3*n) (weights S m) V := by
  let p := fun i => decide (i ∈ S) && V i
  let w := fun i => if V i then weights S m i else 0
  have each (xs : List Nat) : (m+1)*(xs.filter p).length ≤ (xs.map w).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [map_cons,sum_cons,filter_cons]
      by_cases h : p x = true
      · obtain ⟨mem,v⟩ := Bool.and_eq_true_iff.mp h
        have e : w x = m+1 := by simp [w,v,weights,of_decide_eq_true mem]
        rw [ite_eq_left h,e,length_cons,Nat.mul_succ]
        omega
      · rw [ite_eq_right h];omega
  have l : (S.filter V).length ≤ ((range (3*n)).filter p).length := by
    apply List.Nodup.length_le_of_subset (hv.1.filter V)
    intro x h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub hv a,by simp [p,a,b]⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ l) (each _)

theorem partition (S : List Nat) (V : Nat → Bool) :
    (S.filter V).length + (miss S V).length = S.length := by
  unfold miss
  induction S with
  | nil => rfl
  | cons a xs ih => cases h : V a <;> simp [h] <;> omega

def threshold (s w : Nat) := w - w/s

theorem covers (pos : 2 ≤ s) (hv : Valid n S) (m : Nat) (V : Nat → Bool)
    (low : cost (3*n) (weights S m) V < threshold s ((m+1)*S.length)) :
    S.length ≤ s*(miss S V).length := by
  have v := Nat.lt_of_le_of_lt (visible hv m V) low
  have add := congrArg (fun j => (m+1)*j) (partition S V)
  rw [Nat.mul_add] at add
  unfold threshold at v
  have big : (m+1)*S.length / s < (m+1)*(miss S V).length := by omega
  have l := (Nat.div_lt_iff_lt_mul (show 0 < s by omega)).mp big
  rw [Nat.mul_assoc,Nat.mul_comm _ s] at l
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left l)

theorem lift (pos : 2 ≤ s) (hv : Valid n S) (big : 3*s ≤ S.length)
    (hi : S.length ≤ n) (lo : 4*n ≤ solo (3*n) F + 3)
    (stop : Stable n s S F) (m : Nat) :
    threshold s ((m+1)*S.length) ≤ rate (solo (3*n) F + m*S.length) := by
  have mass : 0 < (m+1)*S.length := Nat.mul_pos (by omega) (by omega)
  have t : (m+1)*S.length / s < (m+1)*S.length := Nat.div_lt_self mass pos
  have a : (m+1)*S.length ≤ solo (3*n) F + m*S.length := by rw [Nat.succ_mul];omega
  exact LiftRate.weighted (weights S m) (by omega) (Nat.le_refl _) (fun i _ => positive S m i)
    (sum_all hv m) (fun V l => stop V (covers pos hv m V l))
    (Nat.sub_pos_of_lt t) (Nat.le_trans (Nat.sub_le _ _) a)

end DeltaWeight
