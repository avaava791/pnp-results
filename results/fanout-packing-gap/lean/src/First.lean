module
public import Pair
@[expose] public section

namespace Pairing
open Finset

/-- Compress arbitrary distinct natural labels into an initial segment.
    Each label can only move down. -/
theorem compress {p : Nat} (raw : Fin p → Nat) (inj : Function.Injective raw) :
    ∃ idx : Fin p → Nat, Function.Injective idx ∧
      (∀ i, idx i < p) ∧ ∀ i, idx i ≤ raw i := by
  let C := univ.image raw
  let before (i : Fin p) := C.filter fun n => n < raw i
  have mem (i) : raw i ∈ C := mem_image_of_mem raw (mem_univ i)
  have notin (i) : raw i ∉ before i := by simp [before]
  have inc {i j} (lt : raw i < raw j) : (before i).card < (before j).card := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨h₁,lt_trans h₂ lt⟩
    · intro sub
      exact notin i (sub (mem_filter.mpr ⟨mem i,lt⟩))
  refine ⟨fun i => (before i).card,?_,?_,?_⟩
  · intro i j eq
    apply inj
    rcases lt_trichotomy (raw i) (raw j) with lt|e|gt
    · exact False.elim ((inc lt).ne eq)
    · exact e
    · exact False.elim ((inc gt).ne eq.symm)
  · intro i
    have lt : (before i).card < C.card :=
      card_lt_card ⟨filter_subset _ _,fun sub => notin i (sub (mem i))⟩
    simpa [C,card_image_of_injective _ inj] using lt
  · intro i
    have sub : before i ⊆ range (raw i) := fun _ hn =>
      mem_range.mpr (mem_filter.mp hn).2
    exact (card_le_card sub).trans (card_range _).le

/-- Scan in increasing order. The counters t and f count earlier true and
    false rows. True rows use even labels and false rows odd ones. -/
theorem split_labels {p : Nat} (c : Fin p → Nat) (t f : Nat) :
    ∃ (a : Fin p → Bool) (raw : Fin p → Nat), Function.Injective raw ∧
      (∀ i, a i = true → ∃ j, t ≤ j ∧ j < c i ∧ raw i = 2*j) ∧
      (∀ i, a i = false → ∃ j, f ≤ j ∧ raw i = 2*j+1) ∧
      ∀ i, (if a i then 0 else c i) + raw i / 2 ≤ t+f+i.val := by
  induction p generalizing t f with
  | zero =>
    exact ⟨fun _ => false,fun _ => 0,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    let on := decide (t < c 0)
    let u := if on then t+1 else t
    let v := if on then f else f+1
    let head := if on then 2*t else 2*f+1
    obtain ⟨a,raw,inj,yes,no,bill⟩ := ih (fun i => c i.succ) u v
    have dis (i : Fin n) : head ≠ raw i := by
      cases hi : a i with
      | true =>
        obtain ⟨j,lo,_,eq⟩ := yes i hi
        unfold u at lo
        unfold head
        split_ifs at * <;> omega
      | false =>
        obtain ⟨j,lo,eq⟩ := no i hi
        unfold v at lo
        unfold head
        split_ifs at * <;> omega
    refine ⟨Fin.cons on a,Fin.cons head raw,?_,?_,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [dis,Ne.symm (dis _)]
      exact fun e => inj e
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        intro hi
        exact ⟨t,le_rfl,of_decide_eq_true hi,by simp [head,hi]⟩
      | succ i =>
        simp only [Fin.cons_succ]
        intro h
        obtain ⟨j,lo,lt,eq⟩ := yes i h
        exact ⟨j,by unfold u at lo; split at lo <;> omega,lt,eq⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        intro hi
        exact ⟨f,le_rfl,by simp [head,hi]⟩
      | succ i =>
        simp only [Fin.cons_succ]
        intro h
        obtain ⟨j,lo,eq⟩ := no i h
        exact ⟨j,by unfold v at lo; split at lo <;> omega,eq⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero,Fin.val_zero,head,on,decide_eq_true_eq]
        split_ifs <;> omega
      | succ i =>
        rw [Fin.cons_succ,Fin.cons_succ,Fin.val_succ]
        have sum : u+v = t+f+1 := by unfold u v; split_ifs <;> omega
        exact (bill i).trans (by omega)

theorem first {p h : Nat} (size : p ≤ 2*h) (c : Fin p → Nat) :
    ∃ (a : Fin p → Bool) (idx : Fin p → Nat), Rank.Assigned c a ∧
      (∀ i, a i = false → c i < p) ∧ Function.Injective idx ∧
      (∀ i, idx i < 2*h) ∧ ∀ i, (if a i then 0 else c i) + idx i / 2 ≤ i.val := by
  obtain ⟨a,raw,inj,yes,_,bill⟩ := split_labels c 0 0
  obtain ⟨idx,separate,small,lower⟩ := compress raw inj
  have cap (i) : raw i / 2 < p := by have := bill i; omega
  refine ⟨a,idx,?_,?_,separate,fun i => (small i).trans_le size,?_⟩
  · refine ⟨fun i => if a i then raw i / 2 else p + raw i,?_,?_⟩
    · intro i j eq
      have := cap i
      have := cap j
      apply inj
      dsimp only at eq
      split_ifs at eq with hi hj
      · obtain ⟨u,_,_,hu⟩ := yes i hi
        obtain ⟨v,_,_,hv⟩ := yes j hj
        omega
      all_goals omega
    · intro i hi
      obtain ⟨u,_,lt,hu⟩ := yes i hi
      simp only [ite_eq_left hi]
      omega
  · intro i hi
    have pay := bill i
    rw [hi] at pay
    simp only [Bool.false_eq_true,↓reduceIte] at pay
    omega
  · intro i
    have := bill i
    have := lower i
    omega

#print axioms compress
#print axioms split_labels
#print axioms first
end Pairing
