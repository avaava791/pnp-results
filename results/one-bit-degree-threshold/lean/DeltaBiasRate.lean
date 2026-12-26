import DeltaBiasProfile

namespace DeltaBias
open MaxAffine DeltaVisibility DeltaCone

/-- A visibility witness at each budget, with the arity and excess
    of the construction recorded. -/
theorem path_witness (H : Nat) (room : 2 ≤ H) :
    ∃ e P, 4*e+2 ≤ H ∧ DeltaExpand.Path (3*e+2) (H-(4*e+1)) (w H e) P ∧
      (saving H e+9)^2 ≤ 12*H+81 := by
  have choose : ∃ e, 4*e+2 ≤ H ∧ (saving H e+9)^2 ≤ 12*H+81 := by
    by_cases big : 12 ≤ H
    · obtain ⟨k,hk,hq,_,bd⟩ := DeltaRound.choose (H+6) (by omega)
      obtain ⟨e,rfl⟩ : ∃ e, k=e+2 := ⟨k-2,by omega⟩
      have enough := (Nat.le_div_iff_mul_le (by omega : 0 < e+2)).mp hq
      refine ⟨e,by omega,?_⟩
      rw [show saving H e+9 = 3*(e+2)+(H+6)/(e+2) by unfold saving;omega]
      omega
    have tab : ∀ h : Fin 12, (saving h.val 0+9)^2 ≤ 12*h.val+81 := by decide +kernel
    exact ⟨0,room,tab ⟨H,by omega⟩⟩
  obtain ⟨e,p,bd⟩ := choose
  obtain ⟨P,path⟩ := exists_path p
  exact ⟨e,P,p,path,bd⟩

/-- A visibility witness at each budget, with the arity and excess
    of the construction recorded. -/
theorem witness (H : Nat) (room : 2 ≤ H) :
    ∃ e V F, 4*e+2 ≤ H ∧ Essential (H+1-e) F ∧
      Hard (H+1-e) H V F ∧ Requires (H+1-e) H V F ∧
      V ≤ H ∧ (H-V+9)^2 ≤ 12*H+81 := by
  obtain ⟨e,_,p,path,bd⟩ := path_witness H room
  obtain ⟨ess,a,b⟩ := construction p path
  have eq := (DeltaBias.range p).2
  refine ⟨e,_,_,p,ess,a,b,by omega,?_⟩
  rwa [show H-required H e = saving H e by omega]

theorem bound (H : Nat) : (H-rate H+9)^2 ≤ 12*H+81 := by
  by_cases room : 2 ≤ H
  · obtain ⟨e,V,F,_,_,⟨sz,hard⟩,_,_,bd⟩ := witness H room
    obtain ⟨E,cost,small⟩ := (LimitRate.minimax (H:=H) (by omega)).1 _ _ sz
    have low := hard E cost
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) bd
  have eq : H-rate H = 0 := by
    by_cases h : H=0
    · omega
    have l := (coefficients H (by omega)).2.1
    omega
  rw [eq]
  omega

theorem quadratic (H : Nat) : (H-rate H)*(H-rate H+18) ≤ 12*H := by
  have b := bound H
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at b ⊢
  omega


theorem rate_modulus (j H : Nat) (pos : 0 < H) (large : 12*j^2 < H+18*j) :
    rate H ≤ H ∧ j*(H-rate H) < H := by
  refine ⟨(coefficients H pos).2.2.1,?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul bad (Nat.add_le_add_right bad (18*j))
  have eq : j*(H-rate H)*(j*(H-rate H)+18*j) = j^2*((H-rate H)*(H-rate H+18)) := by
    rw [Nat.mul_comm 18 j,← Nat.mul_add,Nat.pow_two];ac_rfl
  rw [eq] at h
  have m := Nat.le_trans h (Nat.mul_le_mul_left _ (quadratic H))
  have t : j^2*(12*H) = H*(12*j^2) := by ac_rfl
  rw [t] at m
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left large pos) m

theorem uniform (j H : Nat) (pos : 0 < H) (large : 12*j^2 < H+18*j) (k : Nat) (many : 2 ≤ k) :
    Maximum.maximum H k ≤ (k-1)*H ∧
      j*((k-1)*H-Maximum.maximum H k) < (k-1)*H := by
  obtain ⟨_,good⟩ := rate_modulus j H pos large
  refine ⟨(DeltaJump.sandwich H k pos many).2,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left j (DeltaJump.deficit H k pos many))
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left good (by omega)

theorem ninety (H : Nat) (large : 1021 ≤ H) : 9*H < 10*rate H := by
  have h := rate_modulus 10 H (by omega) (by omega)
  omega

end DeltaBias
