import DeltaCone

/- Fix the number N of essential inputs and the exact circuit cost H.
   The guaranteed saving is determined to first order when
   e = H+1-N tends to infinity with e²/H tending to zero. -/
namespace DeltaProfile
open List HalfFamily Cone DeltaCore DeltaCone DeltaExpand TailMin

theorem essential {F : Bits → Bool} {N H : Nat}
    (ok : LiftMap.Robust N H F (fun _ => false)) : Essential N F := by
  intro i hi
  obtain ⟨x,hx,y,hy,z,hz,_,_,a,b,c⟩ := ok.2 i hi
  apply Classical.byContradiction
  intro no
  have stable (w : Bits) (hw : w ∈ cube N) : F (flip w i) = F w := by
    have yes : flip w i ∈ cube N := (cube_mem _ _).mpr
      ((flip_length w _).trans ((cube_mem _ _).mp hw))
    apply Classical.byContradiction
    intro ne
    exact no ⟨_,yes,w,hw,fun j _ nj => by rw [flip_other w _ _ (Ne.symm nj)],ne⟩
  simp only [LiftSpec.response,stable x hx,stable y hy,stable z hz] at a b c
  simp only [ne_eq,Prod.mk.injEq,and_self] at a b c
  exact (by decide +kernel : ∀ p q r : Bool, p ≠ q → p ≠ r → q ≠ r → False) _ _ _ a b c

/-- Full support and exact size at an arbitrary choice of e, independently
    of rounding for the unconstrained maximum. -/
theorem family (H e : Nat) (he : 3 ≤ e) (room : 4*e ≤ H) :
    ∃ F, Essential (H+1-e) F ∧ Hard (H+1-e) H (H+3-3*e-H/e) F := by
  have hq := (Nat.le_div_iff_mul_le (by omega : 0 < e)).mpr room
  obtain ⟨w,hw,sz,_,_,hard⟩ := DeltaBalanced.weights H e he hq
  obtain ⟨P,path⟩ := exists_path hw sz
  have div := Nat.mul_div_le H e
  have q := Nat.mul_le_mul_right (H/e-3) (by omega : 2 ≤ e)
  rw [Nat.mul_sub e] at q
  have z := Nat.zero_le (H/e)
  have firstMul := Nat.mul_le_mul_left e (show 4 ≤ H/e from (Nat.le_div_iff_mul_le (by omega : 0 < e)).mpr room)
  have pos : 0 < H+3-3*e-H/e := by omega
  have a := DeltaExpand.family path (by omega : 0 < 4*e-1) (Q e)
    (by have := DeltaCore.upper (n:=e) (by omega);omega) hard pos (by omega)
  have empty := transfer path (by omega : 0 < 4*e-1) (Q e) hard (fun _ => false)
    (by
      have none (xs : List Nat) : xs.filter (fun _ => false) = [] :=
        eq_nil_iff_forall_not_mem.mpr fun j h => Bool.false_ne_true (mem_filter.mp h).2
      rw [LiftWeight.count,none,length_nil];exact pos)
  have c := essential empty
  have total : 4*e-1+(H+1-4*e) = H := by omega
  have n : 3*e+(H+1-4*e) = H+1-e := by omega
  rw [total,n] at a
  rw [n] at c
  exact ⟨_,c,a⟩

/-- An attained minimum saving over targets using exactly N inputs. -/
def Profile (N H s : Nat) :=
  (∃ F, Essential N F ∧ Hard N H (H-s) F) ∧
  ∀ F, Essential N F → solo N F = H → ∃ E, solo N E < H ∧ fee N E F + s ≤ H

theorem first (P : Nat → Prop) (k : Nat) (h : P k) :
    ∃ s, P s ∧ ∀ j, P j → s ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases low : ∃ j, j < k ∧ P j
    · obtain ⟨j,a,b⟩ := low; exact ih j a b
    exact ⟨k,h,fun j hj => Nat.le_of_not_gt (fun lt => low ⟨j,lt,hj⟩)⟩

theorem bounds (H e : Nat) (he : 3 ≤ e) (room : 4*e ≤ H) :
    ∃ s, Profile (H+1-e) H s ∧ H ≤ (e+2)*s+1 ∧ s ≤ 3*e+H/e-3 := by
  obtain ⟨F,need,cost⟩ := family H e he room
  let P := fun s => ∃ f, Essential (H+1-e) f ∧ Hard (H+1-e) H (H-s) f
  have init : P (3*e+H/e-3) := by
    refine ⟨F,need,?_⟩
    have z := Nat.zero_le (H/e)
    rw [show H-(3*e+H/e-3) = H+3-3*e-H/e by omega]
    exact cost
  obtain ⟨s,⟨f,full,h⟩,minimal⟩ := first P _ init
  have div := Nat.mul_div_le H e
  have q := Nat.mul_le_mul_right (H/e-3) (by omega : 2 ≤ e)
  rw [Nat.mul_sub e] at q
  have z := Nat.zero_le (H/e)
  have firstMul := Nat.mul_le_mul_left e (show 4 ≤ H/e from (Nat.le_div_iff_mul_le (by omega : 0 < e)).mpr room)
  have hi := minimal _ init
  have ks : s ≤ H := by omega
  have low := (DeltaCone.bound h full).2
  rw [show H+1-(H+1-e)=e by omega,show H-(H-s)=s by omega] at low
  refine ⟨s,⟨⟨f,full,h⟩,?_⟩,low,hi⟩
  intro g ess sz
  have pos : 0 < s := by
    by_cases v : s = 0
    · rw [v,Nat.mul_zero] at low;omega
    · omega
  apply Classical.byContradiction
  intro no
  have bad : P (s-1) := by
    refine ⟨g,ess,sz,?_⟩
    intro E small
    have gt : ¬ fee (H+1-e) E g + s ≤ H := fun h => no ⟨E,small,h⟩
    omega
  have m := minimal _ bad
  omega

theorem unique {N H s t : Nat} (a : Profile N H s) (b : Profile N H t) : s=t := by
  obtain ⟨⟨f,hf,m⟩,r⟩ := a
  obtain ⟨⟨g,hg,n⟩,z⟩ := b
  obtain ⟨E,sm,b₁⟩ := z _ hf m.1
  obtain ⟨K,sl,b₂⟩ := r _ hg n.1
  have u := m.2 E sm
  have v := n.2 K sl
  omega

/-- A two-parameter modulus. If e tends to infinity with e²=o(H),
    then e times the minimum saving, divided by H, tends to one. -/
theorem modulus (H e j : Nat) (pos : 1 ≤ j) (low : 4*j ≤ e) (high : 3*j*e^2 ≤ H) :
    ∃ s, Profile (H+1-e) H s ∧
        (j-1)*H ≤ j*(e*s) ∧ j*(e*s) ≤ (j+1)*H := by
  have sq := Nat.mul_le_mul_right e (show 4 ≤ e by omega)
  have pj := Nat.mul_le_mul_right (e^2) (show 1 ≤ 3*j by omega)
  rw [Nat.one_mul] at pj
  have room : 4*e ≤ H := by rw [Nat.pow_two] at pj high;omega
  obtain ⟨s,claim,lower,upper⟩ := bounds H e (by omega) room
  refine ⟨s,claim,?_,?_⟩
  · by_cases good : H ≤ e*s
    · exact Nat.mul_le_mul (by omega) good
    have pay := Nat.mul_le_mul_right s low
    have t := Nat.mul_le_mul_left j lower
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_add] at t
    rw [Nat.sub_mul,Nat.one_mul]
    rw [Nat.mul_assoc 4 j s] at pay
    rw [← Nat.mul_assoc j 2 s,Nat.mul_comm j 2,Nat.mul_assoc 2 j s] at t
    omega
  · have first := Nat.mul_le_mul_left (j*e) (Nat.le_trans upper (Nat.sub_le _ 3))
    have quotient := Nat.mul_le_mul_left j (Nat.mul_div_le H e)
    rw [Nat.mul_add,Nat.mul_assoc j e (H/e),
      show j*e*(3*e)=3*j*e^2 by rw [Nat.pow_two];ac_rfl] at first
    rw [Nat.succ_mul,← Nat.mul_assoc];omega

end DeltaProfile
