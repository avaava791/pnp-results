import DeltaSquare

/- Spread the parity blocks as evenly as possible over the n multipliers.
   The remaining 2n inputs cost one each. Omitting at most one multiplier
   can therefore hide at most 2n + q - 2 units of total weight. -/
namespace DeltaBalanced
open List Cone DeltaCore DeltaDescent LiftMap LiftWeight

def block (q r i : Nat) :=
  if i % 3 = 0 then q - 3 + (if i / 3 ≤ r then 1 else 0) else 1

theorem leading (q r i : Nat) :
    block q r (3*i) = q - 3 + (if i ≤ r then 1 else 0) := by
  simp [block,show 3*i%3 = 0 by omega,show 3*i/3 = i by omega]

private theorem next (n : Nat) (w : Nat → Nat) :
    total (3*(n+1)) w = total (3*n) w + w (3*n) + w (3*n+1) + w (3*n+2) := by
  rw [show 3*(n+1) = 3*n+2+1 by omega]
  simp only [total,range_succ,map_append,sum_append,map_cons,map_nil,sum_cons,
    sum_nil,Nat.add_zero]

theorem mass (n q r : Nat) :
    total (3*n) (block q r) = 2*n + (q-3)*n + min n (r+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [next,ih,leading,Nat.mul_succ (q-3)]
    have one : block q r (3*n+1) = 1 := ite_eq_right (by omega)
    have two : block q r (3*n+2) = 1 := ite_eq_right (by omega)
    rw [one,two]
    split <;> omega

theorem hidden (n q r : Nat) (hq : 4 ≤ q) (V : Nat → Bool) :
    total (3*n) (block q r) ≤ cost (3*n) (block q r) V + 2*n +
      (q-2)*(miss (DeltaCore.all n) V).length := by
  unfold LiftWeight.cost
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have one : block q r (3*n+1) = 1 := ite_eq_right (by omega)
    have two : block q r (3*n+2) = 1 := ite_eq_right (by omega)
    have step : miss (DeltaCore.all (n+1)) V =
        miss (DeltaCore.all n) V ++ (if V (3*n) then [] else [3*n]) := by
      simp only [miss,DeltaCore.all,range_succ (n:=n),map_append,map_cons,map_nil,filter_append]
      cases e : V (3*n) <;> simp [e]
    rw [next,next,step,length_append,Nat.mul_add (q-2),one,two]
    have cap : (if n ≤ r then 1 else 0) ≤ 1 := by split <;> omega
    cases V (3*n) <;> simp only [leading,ite_true,Bool.false_eq_true,ite_false,
      length_nil,length_cons,Nat.mul_zero] <;> omega

theorem weights (H n : Nat) (hn : 3 ≤ n) (hq : 4 ≤ H/n) :
    ∃ w : Nat → Nat, (∀ i < 3*n, 1 ≤ w i) ∧
      total (3*n) w = 3*n+(H+1-4*n) ∧
      (∀ i < 3*n, i ∉ DeltaCore.all n → w i = 1) ∧
      (∀ i < n, w (3*i) = H/n-3+(if i ≤ H%n then 1 else 0)) ∧
      ∀ V, cost (3*n) w V < H+3-3*n-H/n → Robust (3*n) (4*n-1) (Q n) V := by
  have div := Nat.mod_add_div H n
  rw [Nat.mul_comm n] at div
  have rem := Nat.mod_lt H (show 0 < n by omega)
  have mul := Nat.mul_le_mul_right n hq
  have sum : total (3*n) (block (H/n) (H%n)) = 3*n+(H+1-4*n) := by
    rw [mass,Nat.sub_mul,Nat.min_eq_right (by omega)]
    omega
  refine ⟨block (H/n) (H%n),?_,sum,?_,fun i _ => leading _ _ i,?_⟩
  · intro i _
    unfold block
    split <;> omega
  · intro i hi outside
    apply ite_eq_right
    intro e
    exact outside (mem_map.mpr ⟨i/3,mem_range.mpr (by omega),by omega⟩)
  · intro V low
    have big : 2 ≤ (miss (DeltaCore.all n) V).length := by
      apply Nat.le_of_not_gt
      intro small
      have lost := hidden n (H/n) (H%n) hq V
      have upper := Nat.mul_le_mul_left (H/n-2) (show
        (miss (DeltaCore.all n) V).length ≤ 1 by omega)
      rw [Nat.mul_one] at upper
      omega
    refine ⟨?_,DeltaTwo.three big⟩
    intro E sm
    apply Classical.byContradiction
    intro no
    have c : Carries n (miss (DeltaCore.all n) V) (fun x => eval E x []) := by
      apply chain (DeltaCore.self n (DeltaCore.all n)) V E
      intro x hx y hy same eq
      exact Classical.byContradiction fun ne => no ⟨x,hx,y,hy,same,eq,ne⟩
    have valid := (DeltaCore.init n).1
    have m : Valid n (miss (DeltaCore.all n) V) :=
      ⟨valid.1.filter _,fun a h => valid.2 a (mem_filter.mp h).1⟩
    have b := DeltaSquare.pair n (by omega) _ m big _ c
    have u := TailMin.solo_le (n:=3*n) (f:=fun x => eval E x []) (D:=E) (fun _ _ => rfl)
    omega

end DeltaBalanced
