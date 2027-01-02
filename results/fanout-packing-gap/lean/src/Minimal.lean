module
public import GrowthB
public import Proof
@[expose] public section
namespace Lower
open Enumeration Families DAG
open scoped Classical
noncomputable section

theorem smallPacking {k s : Nat} (G : Graph) (size : G.shared.card ≤ k)
    (pos : 0 < s) (no : ¬G.Packed (s+1)) : G.Stop (M k s) := by
  obtain ⟨H,card,packH,stopH⟩ := G.pad k size
  apply (stopH _).mp
  rw [← card]
  by_contra bad
  let b := M H.shared.card s + 1
  choose A enc using H.encoded s b
  have low : ∀ n < b, ¬H.Stop n := by
    intro n lt h
    obtain ⟨v,hv,c⟩ := h
    exact bad ⟨v,hv,c.trans (Nat.le_of_lt_succ lt)⟩
  have ok : contributes A := by
    refine ⟨fun i => (allowed_iff _ _).mpr (complete (enc i)),
      (priceOK H.index.injective enc).mpr ((H.high_iff b).mpr low),?_⟩
    exact mt ((transport H.index.injective (fun i => (tests (enc i)).2)).trans
      (H.many_iff _)).mp (mt (packH _).mp no)
  exact Nat.not_succ_le_self _ ((level _ _ _ pos).mp ⟨A,ok⟩)

def First (k r : Nat) := 0 < r ∧ M k r ≠ candidate k r ∧
    ∀ s, 0 < s → s < r → M k s = candidate k s

theorem first_bad (k : Nat) (e : ∃ r, 0 < r ∧ M k r ≠ candidate k r) :
    ∃ r, First k r := by
  refine ⟨Nat.find e,(Nat.find_spec e).1,(Nat.find_spec e).2,?_⟩
  intro s pos lt
  exact of_not_not fun ne => Nat.find_min e lt ⟨pos,ne⟩

theorem slope (k s t : Nat) : candidate k s + t ≤ candidate k (s+t) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (Nat.add_le_add_right ih 1).trans (rising k _)

/-- Every representation of a reduction costing t units must still
    pack at least r-t+1 rows for the first violation at fixed k. -/
theorem robust {k r s : Nat} (bad : First k r) (H : Graph)
    (size : H.shared.card ≤ k) (pos : 0 < s) (lt : s < r)
    (lb : ¬H.Stop (candidate k r - (r-s))) : H.Packed (s+1) := by
  by_contra no
  have stop := smallPacking H size pos no
  rw [bad.2.2 s pos lt] at stop
  have gap := slope k s (r-s)
  rw [Nat.add_sub_of_le lt.le] at gap
  obtain ⟨x,h,c⟩ := stop
  exact lb ⟨x,h,by omega⟩

theorem jump {k r : Nat} (bad : First k r) :
    M k (r-1) + 2 ≤ M k r := by
  have q := obstructionRegion k r bad.1 bad.2.1
  have hr := q.2.1
  have hi := q.2.2.2.2.1
  rw [bad.2.2 _ (by omega) (by omega)]
  have le := rising k (r-1)
  rw [Nat.sub_add_cancel (by omega)] at le
  omega

#print axioms smallPacking
#print axioms first_bad
#print axioms slope
#print axioms robust
#print axioms jump
end
end Lower
