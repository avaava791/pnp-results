module
public import Full
@[expose] public section
namespace Sharp
open Upper
open scoped Classical
variable {p b : Nat}

theorem early (d c : Fin p → Nat) (b : Nat) :
    ∃ (a : Fin p → Bool) (s : Fin p → Nat),
      Rank.Separate s ∧ (∀ i, b ≤ s i ∧ s i < b+p) ∧
      (∀ i, a i = true → s i < c i) ∧
      (∀ i, a i = false → c i ≤ b+i.val) ∧
      (∀ i, a i = true → s i ≤ b+i.val) ∧
      Legal b (List.ofFn (fun i => (⟨d i,a i,if a i then 0 else c i⟩ : Upper.Row))) := by
  induction p generalizing b with
  | zero =>
    exact ⟨fun _ => false, fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [Legal]⟩
  | succ n ih =>
    let a0 := decide (b < c 0)
    let r := if a0 then b+1 else b
    let s0 := if a0 then b else b+n
    obtain ⟨a,s,inj,lim,yes,no,low,leg⟩ := ih (fun i => d i.succ) (fun i => c i.succ) r
    have dis (i : Fin n) : s0 ≠ s i := by
      have := lim i
      unfold r at this
      unfold s0
      split_ifs at * <;> omega
    refine ⟨Fin.cons a0 a,Fin.cons s0 s,?_,?_,?_,?_,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [dis,Ne.symm (dis _)]
      exact inj _ _
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero,s0]; split <;> omega
      | succ i =>
        rw [Fin.cons_succ]
        have := lim i
        unfold r at this
        split at this <;> omega
    · intro i
      cases i using Fin.cases with
      | zero => simp [a0,s0]; split <;> omega
      | succ i => exact yes i
    · intro i
      cases i using Fin.cases with
      | zero => simp [a0]
      | succ i =>
        rw [Fin.cons_succ,Fin.val_succ]
        intro h
        have := no i h
        unfold r at this
        split at this <;> omega
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero,s0]; intro h; simp [h]
      | succ i =>
        rw [Fin.cons_succ,Fin.cons_succ,Fin.val_succ]
        intro h
        have := low i h
        unfold r at this
        split at this <;> omega
    · rw [List.ofFn_succ]
      by_cases h : b < c 0
      · simpa [Legal,r,a0,h] using (show Legal r _ from leg)
      · simp [Legal,a0,h,le_of_not_gt h]
        simpa [r,a0,h] using leg


def Fits (d c : Fin p → Nat) (B : Nat) :=
  ∃ (a : Fin p → Bool) (t : Fin p → Nat),
    Rank.Assigned c a ∧ Rank.Separate t ∧ (∀ i, t i < p) ∧
    (∀ i, a i = false → c i < p) ∧
    ∀ i, Network.pay (d i) (c i) (a i) + t i ≤ B

theorem repair (hp : 2 ≤ p) (d c : Fin p → Nat) (a : Fin p → Bool)
    (s : Fin p → Nat) (inj : Rank.Separate s)
    (yes : ∀ i, a i = true → s i < c i)
    (no : ∀ i, a i = false → c i < p)
    (earlySlot : ∀ i, a i = true → s i ≤ i.val)
    (flat : ∀ i, Network.pay (d i) (c i) (a i) = b)
    (low : ∀ i, p ≤ i.val + 2 → d i < b) :
    Fits d c (p-2+b) := by
  have small (i) (hi : a i = true) : i.val + 2 < p := by
    have h := flat i
    simp [Network.pay,hi] at h
    by_contra! hn
    exact (low i hn).ne h
  let l : Fin p := ⟨p-1,by omega⟩
  have last : l.val = p-1 := rfl
  have cheap : d l < b := low l (by omega)
  have pos : 0 < c l := by
    have h := flat l
    unfold Network.pay at h
    split at h <;> omega
  let tight := fun n => ∃ i, a i = true ∧ s i = n ∧ c i ≤ p-2
  obtain ⟨h,q,hq,before,drop⟩ :
      ∃ (h : Nat) (q : Fin p), q.val ≤ p-2 ∧
        (∀ i, a i = true → s i < h → p-2 < c i) ∧
        (∀ i, a i = true → s i = h → i = q ∧ c i ≤ p-2) := by
    by_cases ex : ∃ n, tight n
    · obtain ⟨q,aq,sq,cq⟩ := Nat.find_spec ex
      have := small q aq
      refine ⟨Nat.find ex,q,by omega,?_,?_⟩
      · intro i ai lt
        exact Nat.lt_of_not_ge fun ci => Nat.find_min ex lt ⟨i,ai,rfl,ci⟩
      · intro i _ si
        have e := inj i q (si.trans sq.symm)
        exact ⟨e,e.symm ▸ cq⟩
    · refine ⟨p,⟨0,by omega⟩,Nat.zero_le _,?_,?_⟩
      · intro i ai _
        exact Nat.lt_of_not_ge fun ci => ex ⟨_,i,ai,rfl,ci⟩
      · intro i ai si
        have := earlySlot i ai
        omega
  let u := fun i => decide (i = l ∨ (a i = true ∧ s i ≠ h))
  let z := fun (i : Fin p) => if i = l then 0 else
    if a i = true ∧ s i ≠ h then (if s i < h then s i + 1 else s i) else p+i.val
  let t := fun i : Fin p => if i=q then 0 else if i.val=0 then q.val else i.val
  have cap (i) (ai : a i = true) : s i + 2 < p := by
    have := small i ai
    have := earlySlot i ai
    omega
  have distinct : Rank.Separate z := by
    intro i j e
    by_contra ne
    have diff : s i ≠ s j := fun eq => ne (inj i j eq)
    have ai := cap i
    have aj := cap j
    unfold z at e
    split_ifs at e <;> grind
  refine ⟨u,t,⟨z,distinct,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    simp only [u,decide_eq_true_eq] at hi
    rcases hi with rfl|hi
    · simpa [z] using pos
    · have ai := cap i hi.1
      have y := yes i hi.1
      have e := before i hi.1
      unfold z
      split_ifs <;> grind
  · intro i j e
    unfold t at e
    split_ifs at e <;> omega
  · intro i; unfold t; split_ifs <;> omega
  · intro i hi
    by_cases ai : a i = true
    · have eq : s i = h := by
        by_contra ne
        simp [u,ai,ne] at hi
      have := (drop i ai eq).2
      omega
    exact no i (Bool.eq_false_iff.mpr ai)
  · intro i
    have orig := flat i
    by_cases il : i = l
    · subst i
      simp [Network.pay,u]
      unfold t; split_ifs <;> omega
    have ti : t i ≤ p-2 := by unfold t; split_ifs <;> omega
    by_cases change : a i = true ∧ s i = h
    · obtain ⟨e,ci⟩ := drop i change.1 change.2
      simp [Network.pay,change.1] at orig
      have zero : t i = 0 := by simp [t,e]
      rw [zero,Network.pay]
      split <;> omega
    · have same : u i = a i := by
        cases ai : a i <;> simp [u,il,ai] at change ⊢
        exact change
      rw [same,orig]
      omega

#print axioms early
#print axioms repair
end Sharp
