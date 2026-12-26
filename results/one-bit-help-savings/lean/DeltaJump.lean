import LiftRate

/- At every output count, the maximum saving normalized by k−1 lies
   between the residual minimax value and the full budget. In
   particular, convergence of the residual ratio is uniform in k. -/
namespace DeltaJump
open MaxAffine Maximum ScalarCost

theorem sandwich (H k : Nat) (pos : 1 ≤ H) (many : 2 ≤ k) :
    (k-1)*rate H ≤ maximum H k ∧ maximum H k ≤ (k-1)*H := by
  refine ⟨LiftRate.jump pos k,?_⟩
  obtain ⟨h,rfl⟩ : ∃ h, H = h+1 := ⟨H-1,by omega⟩
  obtain ⟨q,size,best⟩ := Maximum.best h many
  have cap := ScalarCost.capped q (h+1+1) k h
  rw [size,best] at cap
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem deficit (H k : Nat) (pos : 1 ≤ H) (many : 2 ≤ k) :
    (k-1)*H - maximum H k ≤ (k-1)*(H-rate H) := by
  have h := (sandwich H k pos many).1
  rw [Nat.mul_sub]
  omega

theorem uniform (H k s : Nat) (pos : 1 ≤ H) (many : 2 ≤ k)
    (h : s*(H-rate H) ≤ 2*H) :
    s*((k-1)*H - maximum H k) ≤ 2*((k-1)*H) := by
  apply Nat.le_trans (Nat.mul_le_mul_left s (deficit H k pos many))
  rw [Nat.mul_left_comm s,Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ h


/-- The normalized finite-output maximum is nonincreasing in the
    output count. No concavity of the maximum is needed. -/
theorem normalized (H k l : Nat) (pos : 1 ≤ H) (many : 2 ≤ k) (more : k ≤ l) :
    (k-1)*maximum H l ≤ (l-1)*maximum H k := by
  obtain ⟨h,rfl⟩ : ∃ h, H = h+1 := ⟨H-1,by omega⟩
  obtain ⟨q,size,win⟩ := Maximum.best h (show 2 ≤ l by omega)
  obtain ⟨a,cap,d,_,w,eq⟩ := ScalarCost.pair (h+1+1) k h q
  have mass := ScalarCost.bound w
  rw [size] at mass
  have atK := Maximum.compare k size
  have atL : price (h+1+1) l h q ≤ a+l*d :=
    ScalarCost.iff_le.mpr ⟨a,cap,d,Nat.le_refl _,w⟩
  let excess := a+d-(h+1)
  have hi : maximum (h+1) l ≤ (l-1)*d + excess := by
    rw [Nat.sub_mul,Nat.one_mul]
    unfold excess
    omega
  have lo : (k-1)*d + excess ≤ maximum (h+1) k := by
    have kd : d ≤ k*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ k by omega)
    rw [Nat.sub_mul,Nat.one_mul]
    unfold excess
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ lo)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (k-1) (l-1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right excess (by omega)) _

/-- One scalar function at each H performs within the stated additive
    error of the optimum simultaneously for every output count. -/
theorem common (H : Nat) (pos : 1 ≤ H) :
    ∃ q, TailMin.solo (H+1) q = H ∧
      ∀ k, 2 ≤ k →
        (k-1)*rate H ≤ price (H+1) k (H-1) q - H ∧
        price (H+1) k (H-1) q - H ≤ maximum H k ∧
        maximum H k - (price (H+1) k (H-1) q - H) ≤ (k-1)*(H-rate H) := by
  obtain ⟨h,rfl⟩ : ∃ h, H = h+1 := ⟨H-1,by omega⟩
  obtain ⟨q,size,_,hard⟩ := LimitRate.hard pos
  refine ⟨q,size,?_⟩
  intro k many
  rw [Nat.add_sub_cancel]
  have lo : (k-1)*rate (h+1) ≤ price (h+1+1) k h q - (h+1) := by
    obtain ⟨a,cap,d,_,w,eq⟩ := ScalarCost.pair (h+1+1) k h q
    have mass := ScalarCost.bound w
    rw [size] at mass
    apply Nat.le_trans (Nat.mul_le_mul_left (k-1) (hard (by omega : a < h+1) w))
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  refine ⟨lo,Maximum.compare k size,?_⟩
  have hi := (sandwich _ k pos many).2
  rw [Nat.mul_sub]
  omega

/-- A bound on the numerator of the error at large k. -/
theorem remainder (H k : Nat) (pos : 1 ≤ H) (many : 2 ≤ k) (late : rate H ≤ k) :
    maximum H k ≤ (k-1)*rate H + H := by
  obtain ⟨u,_,v,_,_,ok⟩ := MaxAffine.coefficients H pos
  have e := ok k many late
  rw [Nat.sub_mul,Nat.one_mul]
  omega

/-- Exact infimum over all k, stated using rational comparison. -/
theorem infimum (H a b : Nat) (pos : 1 ≤ H) :
    (∀ k, 2 ≤ k → (k-1)*a ≤ b*maximum H k) ↔ a ≤ b*rate H := by
  constructor
  · intro all
    let k := b*H + H + 2
    have many : 2 ≤ k := by unfold k;omega
    have bound := (MaxAffine.coefficients H pos).2.2.1
    have late : rate H ≤ k := by unfold k;omega
    have test := Nat.le_trans (all k many)
      (Nat.mul_le_mul_left b (remainder H k pos many late))
    rw [Nat.mul_add,Nat.mul_left_comm b] at test
    apply Nat.le_of_not_gt
    intro gt
    have z := Nat.mul_le_mul_left (k-1) (show b*rate H + 1 ≤ a by omega)
    rw [Nat.mul_succ] at z
    have sm : b*H < k-1 := by unfold k;omega
    omega
  · intro h k _
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (LiftRate.jump pos k)

/-- The optimal relative-error guarantee simultaneously over all k is
    exactly (H−D)/H. The supremum need not occur at a finite k. -/
theorem uniform_iff (H a b : Nat) (pos : 1 ≤ H) :
    (∀ k, 2 ≤ k → b*((k-1)*H - maximum H k) ≤ a*((k-1)*H)) ↔
      b*(H-rate H) ≤ a*H := by
  constructor
  · intro all
    have z : b*H-a*H ≤ b*rate H := by
      apply (infimum H _ b pos).mp
      intro k many
      have test := all k many
      rw [Nat.mul_sub,Nat.mul_left_comm b,Nat.mul_left_comm a] at test
      rw [Nat.mul_sub]
      omega
    rw [Nat.mul_sub]
    omega
  · intro h k many
    apply Nat.le_trans (Nat.mul_le_mul_left b (deficit H k pos many))
    rw [Nat.mul_left_comm b,Nat.mul_left_comm a]
    exact Nat.mul_le_mul_left _ h

/-- A single q achieves the fraction D(H)/M(H,2) of the optimum at
    every output count, including counts before the affine tail. -/
theorem relative (H : Nat) (pos : 1 ≤ H) :
    ∃ q, TailMin.solo (H+1) q = H ∧ ∀ k, 2 ≤ k →
      rate H * maximum H k ≤ maximum H 2 * (price (H+1) k (H-1) q - H) := by
  obtain ⟨q,sz,good⟩ := common H pos
  refine ⟨q,sz,?_⟩
  intro k many
  have z : maximum H k ≤ (k-1)*maximum H 2 := by
    simpa using normalized H 2 k pos (by decide) many
  apply Nat.le_trans (Nat.mul_le_mul_left _ z)
  rw [Nat.mul_left_comm, Nat.mul_comm (rate H), Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (good k many).1

/-- The same optimal error against the capacity bound is possible
    even with the scalar function chosen before the output count. -/
theorem fixed_iff (H a b : Nat) (pos : 1 ≤ H) :
    (∃ q, TailMin.solo (H+1) q = H ∧
      ∀ k, 2 ≤ k → b*((k-1)*H - (price (H+1) k (H-1) q - H)) ≤ a*((k-1)*H)) ↔
      b*(H-rate H) ≤ a*H := by
  constructor
  · rintro ⟨q,sz,good⟩
    apply (uniform_iff H a b pos).mp
    intro k many
    apply Nat.le_trans _ (good k many)
    apply Nat.mul_le_mul_left
    apply Nat.sub_le_sub_left
    obtain ⟨h,rfl⟩ : ∃ h, H = h+1 := ⟨H-1,by omega⟩
    rw [Nat.add_sub_cancel]
    exact Maximum.compare k sz
  · intro h
    obtain ⟨q,sz,good⟩ := common H pos
    refine ⟨q,sz,?_⟩
    intro k many
    have cap := (good k many).1
    have gap : (k-1)*H - (price (H+1) k (H-1) q - H) ≤ (k-1)*(H-rate H) := by
      rw [Nat.mul_sub]
      omega
    apply Nat.le_trans (Nat.mul_le_mul_left b gap)
    rw [Nat.mul_left_comm b,Nat.mul_left_comm a]
    exact Nat.mul_le_mul_left _ h

end DeltaJump
