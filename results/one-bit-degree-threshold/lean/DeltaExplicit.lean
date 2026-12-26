import DeltaRound
import DeltaExpand
import DeltaBalanced

/- Equal up to one bit. The chosen family has exact ordinary cost H,
   and its best saving is of square-root order in both directions. -/
namespace DeltaExplicit
open HalfFamily DeltaCore DeltaExpand TailMin MaxAffine

/-- The exact private minimum for this one function. -/
def Best (N H : Nat) (f : Bits → Bool) (R : Nat) :=
  (∃ E, solo N E < H ∧ fee N E f = R) ∧ ∀ E, solo N E < H → R ≤ fee N E f

private theorem least {N H : Nat} (f : Bits → Bool) (u : Bits → Bool) (low : solo N u < H) :
    ∃ R, Best N H f R := by
  suffices ∀ s, (∃ E, solo N E < H ∧ fee N E f = s) → ∃ R, Best N H f R from
    this _ ⟨u,low,rfl⟩
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro witness
    by_cases b : ∃ E, solo N E < H ∧ fee N E f < s
    · obtain ⟨E,h,e⟩ := b;exact ih _ e ⟨E,h,rfl⟩
    exact ⟨s,witness,fun E h => Nat.le_of_not_gt fun e => b ⟨E,h,e⟩⟩

private theorem estimate {H n R : Nat} (hn : 3 ≤ n) (near : 3*n ≤ H/n+3)
    (block : H/n-3 ≤ H-R) : 3*H < (H-R+5)^2 := by
  have up := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ H (by omega : 0 < n)) (by decide : 0 < 3)
  rw [← Nat.mul_assoc] at up
  have m := Nat.mul_le_mul_right (H/n+1) near
  apply Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le up m)
  apply Nat.le_trans _ (Nat.pow_le_pow_left (by omega : H/n+2 ≤ H-R+5) 2)
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

/-- Inputs are numbered from zero. Exactly the first H%n+1 multipliers
    receive an extra input. Every splitting order works. -/
theorem construction (H : Nat) (big : 18 ≤ H) :
    ∃ (n : Nat) (w : Nat → Nat),
      3 ≤ n ∧ 4 ≤ H/n ∧ 3*n ≤ H/n+3 ∧ (3*n+H/n)^2 ≤ 12*H+9 ∧
      (∀ i < 3*n, i ∉ DeltaCore.all n → w i = 1) ∧
      (∀ i < n, w (3*i) = H/n-3+(if i ≤ H%n then 1 else 0)) ∧
      (∃ P, Path (3*n) (H+1-4*n) w P) ∧
      ∀ P, Path (3*n) (H+1-4*n) w P →
        let N := H+1-n
        let f := fun x => Q n (P x)
        solo N f = H ∧ ∃ R, Best N H f R ∧
          H+3-3*n-H/n ≤ R ∧ H/n-3 ≤ H-R ∧
          3*H < (H-R+5)^2 ∧ (H-R+3)^2 ≤ 12*H+9 := by
  obtain ⟨n,hn,hq,near,bd⟩ := DeltaRound.choose H big
  obtain ⟨w,hw,sz,fix,weights,hard⟩ := DeltaBalanced.weights H n hn hq
  refine ⟨n,w,hn,hq,near,bd,fix,weights,exists_path hw sz,?_⟩
  intro P path
  let k := H+1-4*n
  let N := H+1-n
  let f := fun x => Q n (P x)
  have div := Nat.mul_div_le H n
  have q := Nat.mul_le_mul_right (H/n) hn
  have v := Nat.mul_le_mul_left n hq
  have room : 4*n ≤ H := by omega
  have pos : 0 < H+3-3*n-H/n := by omega
  have total : 4*n-1+k = H := by unfold k;omega
  have count : 3*n+k = N := by unfold k N;omega
  have a := family path (by omega : 0 < 4*n-1) (Q n)
    (by have := DeltaCore.upper (n:=n) (by omega);omega) hard pos (by omega)
  change solo (3*n+k) f = 4*n-1+k ∧
    ∀ E, solo (3*n+k) E < 4*n-1+k → _ ≤ fee (3*n+k) E f at a
  rw [total,count] at a
  have core := DeltaSquare.exact_Q n (by omega)
  obtain ⟨u,t⟩ := DeltaBlock.port _ _ k w P (Q n) (blocks path) hw sz 0 (by omega)
  rw [count] at u t
  have front : w 0 = H/n-2 := by
    have e := weights 0 (by omega)
    simp at e;omega
  have small : solo N (fun x => pack (P x) 0) < H := by omega
  obtain ⟨R,best⟩ := least f _ small
  have lo : H+3-3*n-H/n ≤ R := by
    obtain ⟨E,ok,rfl⟩ := best.1
    exact a.2 E ok
  have high : H/n-3 ≤ H-R := by
    have l := best.2 _ small
    change fee N _ f + _ ≤ _ at t
    omega
  exact ⟨a.1,R,best,lo,high,estimate hn near high,
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) bd⟩

end DeltaExplicit
