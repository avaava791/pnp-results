module
public import Families
@[expose] public section
namespace Families
open Enumeration LocalTree Tree
open scoped Classical
noncomputable section
variable {k r b : Nat}

/-- Intersection description without iteration or a guessed saturation time. -/
def allowed (i : Fin (k+1)) (x : Sig (k+1) r b) :=
  ∀ D : Finset (Sig (k+1) r b), expand i D ⊆ D → x ∈ D

theorem allowed_iff (i : Fin (k+1)) (x : Sig (k+1) r b) :
    allowed i x ↔ x ∈ pool i := by
  constructor
  · intro h
    apply h
    intro z hz
    let N := Fintype.card (Sig (k+1) r b)
    have eq := stable (expand (r:=r) (cap:=b) i) N le_rfl
    rw [chain] at eq
    change z ∈ chain (expand i) N
    rw [← eq]
    exact Finset.mem_union_right _ hz
  · intro hx D close
    obtain ⟨t,h⟩ := reconstruct Fin.val hx
    clear hx
    induction h with
    | base => exact close (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
    | tap j hj => exact close (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Or.inr (Or.inl ⟨j,hj,rfl⟩)⟩)
    | step op _ _ hl hu => exact close (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Or.inr (Or.inr ⟨_,hl,_,hu,op,rfl⟩)⟩)

def contributes (A : Panel k r b) := (∀ i, allowed i (A i)) ∧ admitted A

theorem level (k r b : Nat) (hr : 0 < r) :
    (∃ A : Panel k r b, contributes A) ↔ b ≤ M k r := by
  constructor
  · rintro ⟨A,h,cut,no⟩
    choose T enc using fun i => reconstruct Fin.val ((allowed_iff _ _).mp (h i))
    have inj : Function.Injective (@Fin.val (k+1)) := fun _ _ => Fin.ext
    have ok : valid T := fun i => changeSize (enc i) 0 0
    exact Lower.weaker_test ok (mt (exactPack (order ok)).mp
      (mt (transport inj (fun i => (tests (enc i)).2)).mpr no))
      (protection ((priceOK inj enc).mp cut))
  · intro le
    obtain ⟨G,c,y,n,_,res⟩ := Build.sharp k r hr
    obtain ⟨A,h,_,no,cut⟩ := (Build.threshold k r b).mpr
      ⟨G,c,y,n,fun i lt => res i (lt.trans_le le)⟩
    exact ⟨A,fun i => (allowed_iff _ _).mpr (h i),cut,no⟩

local instance (n p c : Nat) : Fintype (Panel n p c) := Fintype.ofFinite _
def term (k r b : Nat) : Nat :=
  1 - ∏ A : Panel k r b, if contributes A then (0 : Nat) else 1

def formula (k r : Nat) : Nat :=
  ∑ j ∈ Finset.range ((k+1)*r), term k r (j+1)
theorem term_iff (k r b : Nat) (hr : 0 < r) :
    term k r b = if b ≤ M k r then 1 else 0 := by
  unfold term
  split
  · rename_i le
    obtain ⟨A,h⟩ := (level k r b hr).mpr le
    rw [Finset.prod_eq_zero (f:=fun x : Panel k r b => if contributes x then (0:Nat) else 1) (Finset.mem_univ A) (ite_eq_left h)]
    rfl
  · rename_i gt
    have no := mt (level k r b hr).mp gt
    rw [Finset.prod_eq_one (fun A _ => ite_eq_right (fun h => no ⟨A,h⟩))]
    rfl

theorem formula_exact (k r : Nat) (hr : 0 < r) : formula k r = M k r := by
  have le : M k r ≤ (k+1)*r := Nat.findGreatest_le (P:=feasible k r) _
  unfold formula
  rw [← Nat.add_sub_of_le le,Finset.sum_range_add]
  have head : (∑ j ∈ Finset.range (M k r), term k r (j+1)) = M k r := by
    calc
      _ = ∑ _j ∈ Finset.range (M k r), (1 : Nat) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [term_iff _ _ _ hr,ite_eq_left (show j+1 ≤ M k r from Finset.mem_range.mp hj)]
      _ = _ := by simp
  rw [head,Nat.add_eq_left]
  exact Finset.sum_eq_zero fun i _ => by rw [term_iff _ _ _ hr,ite_eq_right (by omega)]

theorem maximum_formula (k r : Nat) (hr : 0 < r) :
    IsGreatest (Build.spectrum k r) (formula k r) := by
  rw [formula_exact k r hr]
  exact Build.dagMaximum k r hr

#print axioms allowed_iff
#print axioms level
#print axioms term_iff
#print axioms formula_exact
#print axioms maximum_formula
end
end Families
