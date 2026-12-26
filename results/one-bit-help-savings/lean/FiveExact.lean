import Maximum
import SmallSix
import DualBatch
import FiveTail

namespace FiveExact
open List HalfFamily Ports TailMin ScalarCost FiveBridge
variable {k h : Nat}

theorem no23 : ¬ One 5 q 3 2 := by
  intro w
  obtain ⟨_,h,t⟩ := bridge w
  exact FiveTail.no23 (MaskSets.cover2 (MaskShapes.two h)) t

theorem size : solo 5 q = 5 := by
  have c := FiveBridge.upper
  by_cases h : solo 5 q ≤ 4
  · exact False.elim (DualBatch.no42 (Bundles.relax (fits h) (by decide) (Nat.le_refl _)))
  · omega

theorem cost (many : 2 ≤ k) : price 5 k 4 q = 3+3*k := by
  apply Nat.le_antisymm
  · obtain ⟨a,d,c,w,l⟩ := SmallSplit.large size (by decide) many
    rw [Nat.mul_comm 3 k]
    exact ScalarCost.iff_le.mpr ⟨a,c,d,l,w⟩
  obtain ⟨a,c,d,_,w,e⟩ := pair 5 k 4 q
  have b := bound w
  rw [size] at b
  have l : 3 ≤ d := by
    by_cases h : d ≤ 2
    · exact False.elim (DualBatch.no42 (Bundles.relax w h c))
    · omega
  have r : d = 3 → 3 ≤ a := by
    intro hd
    by_cases h : a ≤ 2
    · exact False.elim (no23 (Bundles.relax w (by omega) h))
    · omega
  have m := Nat.mul_le_mul_right (d-3) many
  rw [Nat.mul_sub k,Nat.mul_comm k 3] at m
  have y := Nat.mul_le_mul_left k l
  rw [Nat.mul_comm k 3] at y
  omega

theorem witness (many : 2 ≤ k) :
    let F := TagList.add q (range k)
    SharpJump.Different (range k) (5+k) F ∧ Excess.Tight (range k) (5+k) F 5 ∧
    TotalMin.value (range k) (5+k) F 1 4 = 3+4*k ∧
    TotalMin.value (range k) (5+k) F 1 5 = 5+k ∧
    Jump.dropAt (range k) (5+k) F 1 4 = 3*k-2 := by
  obtain ⟨d,t,u,v,j⟩ := realize q (h:=4) many size FiveBridge.zero
  rw [cost many] at u j
  exact ⟨d,t,by omega,v,by omega⟩

theorem maximum_five (many : 2 ≤ k) : Maximum.maximum 5 k = 3*k-2 := by
  have lo := Maximum.compare k (h:=4) size
  have hi := Maximum.large (h:=4) many (by decide)
  rw [cost many] at lo
  change Maximum.maximum 5 k + 2 ≤ k*3 at hi
  rw [Nat.mul_comm k] at hi
  change 3+3*k-5 ≤ Maximum.maximum 5 k at lo
  omega

theorem first_failure (many : 2 ≤ k) :
    (∀ H, 1 ≤ H → H < 5 → Maximum.maximum H k = (k-1)*((H+1)/2)) ∧
    Maximum.maximum 5 k = (k-1)*3+1 := by
  constructor
  · intro H p c
    obtain ⟨u,rfl⟩ : ∃ u, H = u+1 := ⟨H-1,by omega⟩
    exact Maximum.small many (by omega)
  · rw [maximum_five many]
    omega

theorem six_upper (many : 2 ≤ k) : Maximum.maximum 6 k + 3 ≤ 4*k := by
  obtain ⟨r,s,t⟩ := Maximum.best 5 many
  obtain ⟨a,d,c,w,z⟩ := SmallSix.six s many
  have l := ScalarCost.iff_le.mpr ⟨a,c,d,z,w⟩
  change Maximum.maximum (5+1) k + 3 ≤ _
  omega

end FiveExact
