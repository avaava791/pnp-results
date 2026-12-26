import Maximum

/- At k=H+1 the winning price determines both its slope and its
   intercept. The bound a+d ≥ H for each feasible split lets us
   propagate that ordering already from k ≥ D. -/
namespace MaxAffine
open HalfFamily Ports TailMin ScalarCost Maximum
variable {h a d A D k : Nat}

/-- With all intercepts below H, one comparison at H+1 orders the slopes. -/
theorem slope (cap : A ≤ h) (le : a + (h+2)*d ≤ A + (h+2)*D) : d ≤ D := by
  by_cases sm : d ≤ D
  · exact sm
  have m := Nat.mul_le_mul_left (h+2) (show D+1 ≤ d by omega)
  rw [Nat.mul_succ] at m
  omega

/-- When D is strictly larger than d, the intercept advantage of
    a is at most D−1. For k ≥ d, k*(D-d) already covers that amount. -/
theorem preserve (left : a ≤ h) (right : A ≤ h) (mass : h+1 ≤ A + D)
    (le : a + (h+2)*d ≤ A + (h+2)*D) (pos : 1 ≤ k) (enough : d ≤ k ∨ D ≤ k) :
    a + k*d ≤ A + k*D := by
  have order := slope right le
  by_cases eq : d = D
  · subst D
    omega
  obtain ⟨r,rfl⟩ : ∃ r, D = d + r + 1 := ⟨D-d-1,by omega⟩
  have m := Nat.mul_le_mul_right r pos
  rw [Nat.one_mul] at m
  rw [Nat.mul_succ,Nat.mul_add]
  omega

/-- A single scalar function, and one pair of gate budgets for it,
    work for every sufficiently large number of outputs. -/
theorem stable (H : Nat) (pos : 1 ≤ H) :
    ∃ (q : Bits → Bool) (A D : Nat),
      solo (H+1) q = H ∧ A ≤ H-1 ∧ 1 ≤ D ∧ D ≤ H ∧ H ≤ A+D ∧
      (5 ≤ H → D ≤ H-2) ∧ One (H+1) q D A ∧
      ∀ k, 2 ≤ k → D ≤ k →
        price (H+1) k (H-1) q = A + k*D ∧ maximum H k + H = A + k*D := by
  obtain ⟨h,rfl⟩ : ∃ h, H = h+1 := ⟨H-1,by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨q,sz,win⟩ := best h (show 2 ≤ h+2 by omega)
  obtain ⟨A,ca,D,cd,w,eq⟩ := pair (h+1+1) (h+2) h q
  have mass := bound w
  rw [sz] at mass cd
  refine ⟨q,A,D,sz,ca,by omega,cd,mass,?_,w,?_⟩
  · intro big
    have b := Maximum.large (show 2 ≤ h+2 by omega) big
    exact slope (show h+1-2 ≤ h by omega) (a:=A) (by omega)
  intro k many enough
  have cost : price (h+1+1) k h q = A + k*D := by
    apply Nat.le_antisymm (ScalarCost.iff_le.mpr ⟨A,ca,D,Nat.le_refl _,w⟩)
    obtain ⟨a,c,d,_,v,t⟩ := pair (h+1+1) k h q
    have l := bound v
    rw [sz] at l
    have trial : price (h+1+1) (h+2) h q ≤ a + (h+2)*d :=
      ScalarCost.iff_le.mpr ⟨a,c,d,Nat.le_refl _,v⟩
    rw [← t]
    exact preserve ca c l (Nat.le_trans (Nat.le_of_eq eq) trial) (by omega) (.inl enough)
  refine ⟨cost,Nat.le_antisymm ?_ ?_⟩
  · obtain ⟨q',s',winner⟩ := best h many
    obtain ⟨a,c,d,_,v,t⟩ := pair (h+1+1) (h+2) h q'
    have upperAt := compare (h+2) s'
    have l : a + (h+2)*d ≤ A + (h+2)*D := by omega
    rw [← winner]
    exact ScalarCost.iff_le.mpr ⟨a,c,d,preserve c ca mass l (by omega) (.inr enough),v⟩
  · have l := compare k sz
    omega

theorem affine (H : Nat) (pos : 1 ≤ H) :
    ∃ A D, A ≤ H-1 ∧ 1 ≤ D ∧ D ≤ H ∧
      ∀ k, 2 ≤ k → D ≤ k → maximum H k + H = A + k*D := by
  obtain ⟨_,A,D,_,a,b,c,_,_,_,w⟩ := stable H pos
  exact ⟨A,D,a,b,c,fun k many enough => (w k many enough).2⟩

/-- A single value at H+1 outputs determines both coefficients. -/
def sample (H : Nat) := maximum H (H+1) + H
def offset (H : Nat) := sample H % (H+1)
def rate (H : Nat) := sample H / (H+1)

theorem coefficients (H : Nat) (pos : 1 ≤ H) :
    offset H ≤ H-1 ∧ 1 ≤ rate H ∧ rate H ≤ H ∧ H ≤ offset H + rate H ∧
      (5 ≤ H → rate H ≤ H-2) ∧
      ∀ k, 2 ≤ k → rate H ≤ k → maximum H k + H = offset H + k*rate H := by
  obtain ⟨_,A,D,_,ca,pd,cd,l,sm,_,ok⟩ := stable H pos
  have s : sample H = A + (H+1)*D := (ok (H+1) (by omega) (by omega)).2
  have a : offset H = A := by
    rw [offset,s,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have d : rate H = D := by
    rw [rate,s,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  rw [a,d]
  exact ⟨ca,pd,cd,l,sm,fun k many enough => (ok k many enough).2⟩

theorem predict (H k : Nat) (pos : 1 ≤ H) (many : 2 ≤ k) (enough : rate H ≤ k) :
    maximum H k = offset H + k*rate H - H := by
  have e := (coefficients H pos).2.2.2.2.2 k many enough
  rw [← e,Nat.add_sub_cancel]

theorem increment (H k : Nat) (pos : 1 ≤ H) (many : 2 ≤ k) (enough : rate H ≤ k) :
    maximum H (k+1) = maximum H k + rate H := by
  have e := (coefficients H pos).2.2.2.2.2
  have l := e k many enough
  have r := e (k+1) (by omega) (by omega)
  rw [Nat.succ_mul] at r
  omega

end MaxAffine
