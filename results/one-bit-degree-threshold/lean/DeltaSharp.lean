import DeltaResult
import DeltaTwo

/- The stronger estimate here is conditional on the exact pair bound,
   whose separate proof includes two small finite enumerations. No file
   in the derivation of DeltaResult depends on this hypothesis. -/
namespace DeltaSharp
open List HalfFamily DeltaCore DeltaDescent DeltaWeight LiftMap LiftWeight MaxAffine
open Cone

def PairBound : Prop :=
  ∀ n : Nat, 3 ≤ n → ∀ S : List Nat, Valid n S → 2 ≤ S.length →
    ∀ F, Carries n S F → 4*n ≤ TailMin.solo (3*n) F + 1

/-- The encoder inequality at a single number of triples. -/
def PairAt (n : Nat) : Prop :=
  ∀ S : List Nat, Valid n S → 2 ≤ S.length →
    ∀ F, Carries n S F → 4*n ≤ TailMin.solo (3*n) F + 1

theorem progression_at (n m : Nat) (big : 3 ≤ n) (pos : 1 ≤ m) (floor : PairAt n) :
    (n-1)*m ≤ rate (n*m + 3*n - 1) := by
  obtain ⟨S,valid,len⟩ : ∃ S, Valid n S ∧ S.length=n ∧ S=DeltaCore.all n :=
    ⟨_,(DeltaCore.init n).1,(DeltaCore.init n).2,rfl⟩
  obtain ⟨len,rfl⟩ := len
  let S := DeltaCore.all n
  have hard (V : Nat → Bool) (lo : cost (3*n) (weights S (m-1)) V < (n-1)*m) :
      Robust (3*n) (4*n-1) (Q n) V := by
    have l := Nat.lt_of_le_of_lt (visible valid _ _) lo
    rw [Nat.sub_add_cancel pos,Nat.mul_comm m] at l
    have part := partition S V
    have big' : 2 ≤ (miss S V).length := by
      have v := Nat.lt_of_mul_lt_mul_right l
      change (S.filter V).length < _ at v
      change S.length = n at len
      omega
    refine ⟨?_,DeltaTwo.three big'⟩
    intro E sm
    apply Classical.byContradiction
    intro no
    have c : Carries n (miss S V) (fun x => eval E x []) := by
      apply chain (DeltaCore.self n S) V E
      intro x hx y hy same eq
      exact Classical.byContradiction fun ne => no ⟨x,hx,y,hy,same,eq,ne⟩
    have v : Valid n (miss S V) := ⟨valid.1.filter _,fun a h => valid.2 a (mem_filter.mp h).1⟩
    have b := floor _ v big' _ c
    have u := TailMin.solo_le (n:=3*n) (f:=fun x => eval E x []) (D:=E) (fun _ _ => rfl)
    omega
  have a : 4*n-1 + (m-1)*n = n*m + 3*n - 1 := by
    have p := Nat.mul_le_mul_left n pos
    rw [Nat.mul_comm (m-1),Nat.mul_sub,Nat.mul_one]
    omega
  have le : (n-1)*m ≤ 4*n-1 + (m-1)*n := by rw [a,Nat.sub_mul,Nat.one_mul];omega
  rw [← a]
  apply LiftRate.weighted (n:=3*n) (f:=Q n) (weights S (m-1)) (by omega) _
    (fun i _ => positive _ _ i) _ hard (Nat.mul_pos (by omega) pos) le
  · have h := DeltaCore.upper (n:=n) (by omega);omega
  · rw [sum_all valid,len]

theorem progression (floor : PairBound)
    (n m : Nat) (big : 3 ≤ n) (pos : 1 ≤ m) :
    (n-1)*m ≤ rate (n*m + 3*n - 1) :=
  progression_at n m big pos (floor n big)

private theorem square (H : Nat) : ∃ t : Nat, 3*t^2 ≤ H ∧ H < 3*(t+1)^2 := by
  suffices ∀ u : Nat, H < 3*(u+1)^2 → ∃ t : Nat, 3*t^2 ≤ H ∧ H < 3*(t+1)^2 from
    this H (by
      have p := Nat.pow_le_pow_right (n:=H+1) (by omega) (show 1 ≤ 2 by omega)
      rw [Nat.pow_one] at p
      omega)
  intro u
  induction u with
  | zero => intro h; exact ⟨0,by simp,h⟩
  | succ u ih =>
    intro h
    by_cases step : H < 3*(u+1)^2
    · exact ih step
    · exact ⟨u+1,by omega,h⟩

private theorem product (a b : Nat) (pos : 4 ≤ b) (lo : a ≤ b+3) (hi : b ≤ a+3) :
    (a+b+2)^2 < 4*(a+3)*b+12 := by
  have rewrite (x d : Nat) : (x+(x+d))^2 = 4*x*(x+d)+d^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
    rw [Nat.mul_assoc 4 x x,Nat.mul_assoc 4 x d,Nat.mul_comm d x]
    omega
  have e : (a+b)^2 ≤ 4*a*b+9 := by
    rcases Nat.le_total a b with l|l
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [rewrite];have w := Nat.pow_le_pow_left (show d ≤ 3 by omega) 2;omega
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.add_comm (b+d),rewrite,Nat.mul_assoc 4 (b+d),Nat.mul_comm (b+d),← Nat.mul_assoc]
      have w := Nat.pow_le_pow_left (show d ≤ 3 by omega) 2;omega
  have expansion : (a+b+2)^2 = (a+b)^2 + 4*a+4*b+4 := by
    rw [Nat.pow_two (a+b+2),Nat.add_mul (a+b) 2,Nat.mul_add (a+b) (a+b) 2,← Nat.pow_two]
    omega
  rw [expansion,Nat.mul_add 4 a 3,Nat.add_mul]
  omega

/-- For a fixed budget, only the corresponding number of triples is used. -/
theorem shifted_at (H : Nat) (large : 12 ≤ H)
    (floor : ∀ t : Nat, 2 ≤ t → 3*t^2 ≤ H → H < 3*(t+1)^2 → PairAt (t+1)) :
    (H-rate H+2)^2 < 12*(H+1) := by
  obtain ⟨t,down,up⟩ := square H
  have two : 2 ≤ t := by
    by_cases e : t+1 ≤ 2
    · have b := Nat.pow_le_pow_left e 2;omega
    · omega
  let q := H/(t+1)
  have hi : (t+1)*q ≤ H := Nat.mul_div_le _ _
  have lo : H < (t+1)*(q+1) := Nat.lt_mul_div_succ H (by omega)
  have qp : 4 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).mpr
    have tt := Nat.mul_le_mul_left t two
    rw [Nat.pow_two] at down;omega
  have bigger : 3*t ≤ q+3 := by
    apply Nat.le_of_not_gt
    intro fail
    have p := Nat.mul_le_mul_left (t+1) (show q+1+3 ≤ 3*t by omega)
    rw [Nat.mul_add _ (q+1),Nat.mul_left_comm _ 3 t,Nat.add_mul t 1 t,Nat.one_mul] at p
    rw [Nat.pow_two] at down
    omega
  have smaller : q ≤ 3*t+3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t+1 by omega)
    rw [show 3*t+3 = 3*(t+1) by omega, Nat.mul_left_comm,← Nat.pow_two]
    omega
  have b := progression_at (t+1) (q-2) (by omega) (by omega) (floor t two down up)
  have w : H ≤ (t+1)*(q-2)+3*(t+1)-1 := by
    rw [Nat.mul_add,Nat.mul_one] at lo
    rw [Nat.mul_sub];omega
  have back := LiftRate.backward (by omega : 1 ≤ H) w
  have deficit : H-rate H ≤ 3*t+q := by
    rw [Nat.add_sub_cancel] at b
    rw [Nat.add_mul,Nat.one_mul] at back b
    omega
  have c := product (3*t) q qp bigger smaller
  rw [show 4*(3*t+3) = 12*(t+1) by omega,Nat.mul_assoc 12] at c
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right deficit 2) 2)
  have h := Nat.mul_le_mul_left 12 hi
  omega

theorem conditional_at (H : Nat) (large : 12 ≤ H)
    (floor : ∀ t : Nat, 2 ≤ t → 3*t^2 ≤ H → H < 3*(t+1)^2 → PairAt (t+1)) :
    (H-rate H)^2 < 12*H := by
  have p := shifted_at H large floor
  by_cases tiny : H-rate H ≤ 2
  · have h := Nat.pow_le_pow_left tiny 2
    omega
  rw [Nat.pow_two (_+2),Nat.add_mul,Nat.mul_add (H-rate H),← Nat.pow_two] at p
  omega

/-- Integer form of H-D(H) < 2 sqrt(3(H+1)) - 2. -/
theorem shifted (floor : PairBound) (H : Nat) (large : 12 ≤ H) :
    (H-rate H+2)^2 < 12*(H+1) :=
  shifted_at H large (fun t ht _ _ => floor (t+1) (by omega))

theorem conditional (floor : PairBound) (H : Nat) (large : 12 ≤ H) :
    (H-rate H)^2 < 12*H :=
  conditional_at H large (fun t ht _ _ => floor (t+1) (by omega))

end DeltaSharp
