import ThinJump
import SharpJump

namespace SixJump
open List HalfFamily MaskSpec Ports TotalMin TailMin Jump

variable {V : Type} {ids : List V}

theorem copies_five (many : 2 ≤ ids.length) (no33 : ¬One 4 q 3 3) (no52 : ¬One 4 q 2 5) :
    value ids 4 (fun _ => q) 1 5 = 4 + ids.length * 3 := by
  apply Nat.le_antisymm (TotalMin.iff_le.mp (CopyBlocks.low.mpr
    ⟨4,by decide,3,Nat.le_refl _,ThinJump.split43⟩))
  obtain ⟨a,c,d,l,w⟩ := CopyBlocks.low.mp
    (TotalMin.iff_le.mpr (Nat.le_refl (value ids 4 (fun _ => q) 1 5)))
  have s := ThinJump.bound w
  rw [ThinJump.minimum no52] at s
  by_cases small : d ≤ 2
  · exact False.elim (no52 (Bundles.relax w small c))
  by_cases short : d = 3
  · have h : 4 ≤ a := Nat.lt_of_not_ge fun bad =>
      no33 (Bundles.relax w (by omega) bad)
    subst d
    exact Nat.le_trans (Nat.add_le_add_right h _) l
  have m := Nat.mul_le_mul_right (d-3) many
  rw [Nat.mul_sub ids.length] at m
  omega

theorem copies_six (many : 2 ≤ ids.length) (no52 : ¬One 4 q 2 5) :
    value ids 4 (fun _ => q) 1 6 = 6 := by
  apply Nat.le_antisymm (TotalMin.iff_le.mp (CopyBlocks.low.mpr
    ⟨6,Nat.le_refl _,0,by simp,ThinJump.split60⟩))
  obtain ⟨a,_,d,l,w⟩ := CopyBlocks.low.mp
    (TotalMin.iff_le.mpr (Nat.le_refl (value ids 4 (fun _ => q) 1 6)))
  have s := ThinJump.bound w
  rw [ThinJump.minimum no52] at s
  have m := Nat.mul_le_mul_right d many
  omega

theorem family [DecidableEq V] (nd : ids.Nodup) (many : 2 ≤ ids.length)
    (no33 : ¬One 4 q 3 3) (no52 : ¬One 4 q 2 5) :
    let F := TagList.add q ids
    let n := 4+ids.length
    SharpJump.Different ids n F ∧
    Excess.Tight ids n F 6 ∧
    value ids n F 1 5 = 4 + 4*ids.length ∧
    value ids n F 1 6 = 6 + ids.length ∧
    dropAt ids n F 1 5 = 3*(ids.length-1)+1 := by
  intro F n
  have lift (h : Nat) : value ids n F 1 h = value ids 4 (fun _ => q) 1 h + ids.length :=
    TagList.lift ThinJump.zero ThinJump.live nd (Subset.refl ids) 1 h
  have s : Savings.separate ids 4 (fun _ => q) = ids.length * 6 := by
    have h : ids.map (Savings.solo 4 (fun _ => q)) = ids.map (fun _ => 6) :=
      map_congr_left fun i _ => (Excess.same 4 _ i).trans (ThinJump.minimum no52)
    rw [Savings.separate,h,map_const',sum_replicate_nat]
  have e := lift 0
  rw [TotalMin.zero,TotalMin.zero,s] at e
  have l := lift 5
  have r := lift 6
  rw [copies_five many no33 no52] at l
  rw [copies_six many no52] at r
  refine ⟨fun _ hi _ _ ne => TagList.distinct ThinJump.zero hi ne,
    (tight_iff many).mp ?_,by omega,r,?_⟩
  · rw [slack,e,r]
    omega
  · rw [dropAt,l,r]
    omega

end SixJump
