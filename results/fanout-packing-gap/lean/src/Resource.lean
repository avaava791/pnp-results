module
public import Mathlib.Algebra.BigOperators.Fin
public import Bank
public import Guard
public import Cases
@[expose] public section
namespace Lower
open LocalTree Tree Profile Enumeration
open scoped Classical

def last (k d h c : Nat) : Tree :=
  bank (bank (guard k (d+2)) (guard k (d+1)) h) (guard k d) c

def model (k d h c : Nat) : Grove k :=
  fun i => if i.val = k then last k d h c else bundle (h-1)

variable {k d h c p : Nat}

theorem allowed (pos : 0 < d) (le : d+2 ≤ k) : valid (model k d h c) := by
  intro i
  unfold model
  split
  · next eq =>
    have same : i = Fin.last k := Fin.ext eq
    subst i
    exact bank_ok (bank_ok (guard_ok (by omega) le)
      (guard_ok (by omega) (by omega)) h) (guard_ok pos (by omega)) c
  · exact wired _ _

def shortage (k d : Nat) (v : Reading) := d+2-weight k v

theorem demand (pos : 0 < d) (le : d+2 ≤ k) (v : Fin p → Reading)
    (act : Able (last k d h c) v (fun _ => true)) :
    (∑ i, shortage k d (v i)) ≤ 2*c+h := by
  let D := fun i => shortage k d (v i)
  have base (a) (ha : Able (guard k (d+2)) v a) : debt D a ≤ 0 := by
    obtain ⟨x,_,hx⟩ := ha
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    split
    · next ai =>
      exact Nat.sub_eq_zero_of_le ((guard_iff (by omega) le _ _).mp (hx _ ai))
    · rfl
  have mid := bank_charge (g:=guard k (d+1)) (w:=1) D v base (by
    intro i x hx
    have := (guard_iff (d:=d+1) (k:=k) (by omega) (by omega) _ _).mp hx
    unfold D shortage
    omega) h
  have cost := bank_charge (g:=guard k d) (w:=2) D v mid (by
    intro i x hx
    have := (guard_iff (k:=k) pos (by omega) _ _).mp hx
    unfold D shortage
    omega) c _ act
  simpa [debt,D,Nat.mul_comm,Nat.add_comm] using cost

theorem impossible (pos : 0 < d) (le : d+2 ≤ k) (ph : 0 < h)
    (lt : k*h + (2*c+h) < p*(d+2)) : ¬successful (model k d h c) p := by
  intro ok
  obtain ⟨v,o,f⟩ := (exactPack (order (allowed pos le))).mp ok
  have lastA := f (Fin.last k)
  simp only [model,Fin.val_last,ite_true] at lastA
  change ∀ j, v j k = true at o
  simp only [o] at lastA
  have need := demand pos le v lastA
  have supply : (∑ i, weight k (v i)) ≤ k*h := by
    unfold weight
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : Fin k, h := by
        apply Finset.sum_le_sum
        intro j _
        have hj := f j.castSucc
        simp only [model,Fin.val_castSucc,ite_eq_right j.isLt.ne] at hj
        rw [← Finset.sum_filter]
        have cnt := capacity (h-1) v _ hj
        simpa [Nat.sub_add_cancel ph] using cnt
      _ = _ := by simp
  have enough : p*(d+2) ≤ (∑ i, weight k (v i)) + ∑ i, shortage k d (v i) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin p, (d+2) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        unfold shortage
        omega
  omega


theorem strong (pos : 0 < d) (le : d+2 ≤ k) (ph : 0 < h) (ch : c ≤ h) :
    resistant (model k d h c) ((k-d)*h+c) := by
  let B := (k-d)*h+c
  have wide : h ≤ B := by
    have := Nat.mul_le_mul_right h (show 1 ≤ k-d by omega)
    rw [Nat.one_mul] at this
    unfold B
    omega
  apply protection
  intro v off
  change v k = false at off
  rw [Fin.sum_univ_castSucc]
  have prior : (∑ i : Fin k, if v i.val then 0 else (bundle (h-1)).price B v) +
      weight k v*h = k*h := by
    rw [weight,Finset.sum_mul,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin k, h := by
        apply Finset.sum_congr rfl
        intro i _
        cases vi : v i.val <;> simp [bundlePrice,Nat.sub_add_cancel ph,Nat.min_eq_right wide]
      _ = _ := by simp
  have priorEq (i : Fin k) : model k d h c i.castSucc = bundle (h-1) :=
    ite_eq_right i.isLt.ne
  simp_rw [priorEq,Fin.val_castSucc,Fin.val_last,off]
  simp only [Bool.false_eq_true,ite_false,model,Fin.val_last,ite_true]
  change B ≤ (∑ i : Fin k, if v i.val then 0 else (bundle (h-1)).price B v)
    + (last k d h c).price B v
  have mid := bank_price (t:=guard k (d+2)) (g:=guard k (d+1)) h B v
    (d+1 ≤ weight k v) (fun ok x => (guard_iff (by omega) (by omega) v x).mpr ok)
  have fin := bank_price (t:=bank (guard k (d+2)) (guard k (d+1)) h) (g:=guard k d)
    c B v (d ≤ weight k v) (fun ok x => (guard_iff pos (by omega) v x).mpr ok)
  unfold last
  by_cases high : d+2 ≤ weight k v
  · have price : B ≤ (guard k (d+2)).price B v := by
      by_contra! lt
      obtain ⟨x,no,_⟩ := deletion _ _ _ lt
      exact no ((guard_iff (by omega) le v x).mpr high)
    omega
  have eq : B + d*h = k*h + c := by
    unfold B
    rw [Nat.add_right_comm,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  by_cases low : weight k v < d
  · have small := Nat.mul_le_mul_right h (show weight k v+1 ≤ d from low)
    rw [Nat.add_mul,Nat.one_mul] at small
    omega
  rcases (show weight k v = d ∨ weight k v = d+1 by omega) with hw|hw
  · rw [hw] at prior
    rw [ite_eq_left (by omega)] at fin
    omega
  · rw [hw,Nat.add_mul,Nat.one_mul] at prior
    rw [ite_eq_left (by omega)] at fin mid
    omega

theorem build (k d h c r : Nat) (pos : 0 < d) (le : d+2 ≤ k) (ph : 0 < h)
    (ch : c ≤ h) (lt : k*h + (2*c+h) < (r+1)*(d+2)) : Achieve k d h c r := by
  obtain ⟨G,size,pp,st⟩ := Build.compile (model k d h c) (allowed pos le)
  refine ⟨G,size,mt (pp _).mp (impossible pos le ph lt),?_⟩
  intro n small stop
  obtain ⟨x,w,hw,o,cost⟩ := (st n).mp stop
  exact small.not_ge ((strong pos le ph ch x w hw o).trans cost)

theorem odd_odd (m q : Nat) : M (2*m+1) (2*q+1) = m*(q+1)+(2*q+1) :=
  odd_case build m q

theorem three (r : Nat) (pos : 0 < r) : M 3 r = (r+2)/2+r :=
  three_case build r pos

#print axioms allowed
#print axioms demand
#print axioms impossible
#print axioms strong
#print axioms build
#print axioms odd_odd
#print axioms three
end Lower
