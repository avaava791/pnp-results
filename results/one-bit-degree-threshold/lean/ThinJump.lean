import MaskSpec
import TagList
import CopyBlocks

/- The truth-function q has a six-gate DAG and a different 4+3
   one-bit split. Only the two indicated exclusion tests are needed
   to certify the exact jump. Arguments of Ports.One are tail, bank. -/
namespace ThinJump
open List HalfFamily Cone Ports TailMin TotalMin Jump MaskSpec

def ids := [false,true]
def F := TagList.add q ids
def copies : Bool → Bits → Bool := fun _ => q

def six : Circuit :=
  ⟨[⟨Bool.or, .gate 2, .gate 0⟩,
    ⟨fun a b => a && !b, .input 1, .gate 0⟩,
    ⟨Bool.xor, .input 0, .gate 2⟩,
    ⟨fun a b => a && !b, .gate 0, .gate 1⟩,
    ⟨Bool.xor, .input 0, .input 3⟩,
    ⟨Bool.xor, .input 2, .input 3⟩],.gate 0⟩

/-- r = z OR w. Send (r XOR y) AND NOT (r XOR x). -/
def bank : Circuit :=
  ⟨[⟨fun a b => a && !b, .gate 1, .gate 0⟩,
    ⟨Bool.xor, .gate 1, .input 0⟩,
    ⟨Bool.xor, .gate 0, .input 1⟩,
    ⟨Bool.or, .input 2, .input 3⟩],.gate 0⟩

/-- q = x XOR ((z AND w) OR message). -/
def tail : Circuit :=
  ⟨[⟨Bool.xor, .input 0, .gate 0⟩,
    ⟨Bool.or, .gate 0, .message 0⟩,
    ⟨Bool.and, .input 2, .input 3⟩], .gate 0⟩

theorem zero : q (CenterPlan.base 4) = false := rfl

theorem live : ∃ x ∈ cube 4, q x = true :=
  ⟨[true,false,false,false],by decide,rfl⟩

theorem different : ∃ x ∈ cube 6, F false x ≠ F true x :=
  TagList.distinct (js:=ids) zero mem_cons_self (by decide)

theorem split43 : One 4 q 3 4 := by
  refine ⟨bank,tail,Nat.le_refl _,Nat.le_refl _,?_⟩
  intro x _
  have id (a b c d : Bool) :
      (a ^^ ((c && d) || ((((c || d) ^^ b) && !((c || d) ^^ a))))) =
      (((a ^^ d) && !(c ^^ d)) || (b && !(a ^^ (c ^^ d)))) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact id (x[0]?.getD false) (x[1]?.getD false) (x[2]?.getD false) (x[3]?.getD false)

theorem direct {a : Nat} (cap : solo 4 q ≤ a) : One 4 q 0 a := by
  obtain ⟨E,l,v⟩ := solo_optimal 4 q
  exact ⟨E,⟨[],.message 0⟩,l ▸ cap,Nat.le_refl _,v⟩

theorem upper : solo 4 q ≤ 6 :=
  solo_le (D:=six) (fun _ _ => rfl)

theorem split60 : One 4 q 0 6 := direct upper

theorem minimum (no52 : ¬One 4 q 2 5) : solo 4 q = 6 := by
  apply Nat.le_antisymm upper
  exact Nat.lt_of_not_ge (fun le => no52 (Bundles.relax (direct le) (by decide) (Nat.le_refl _)))

theorem bound {a d : Nat} (w : One 4 q d a) : solo 4 q ≤ a+d := by
  obtain ⟨E,D,e,l,t⟩ := w
  let u := fun x => eval E x []
  have prefixCost := solo_le (n:=4) (D:=E) (f:=u) (fun _ _ => rfl)
  have extra := TailMin.iff_le.mp (show TailMin.Can 4 u q d from ⟨D,l,t⟩)
  exact Nat.le_trans (TailMin.lower 4 u q) (Nat.add_le_add (Nat.le_trans prefixCost e) extra)

theorem lift (h : Nat) : value ids 6 F 1 h = value ids 4 copies 1 h + 2 :=
  TagList.lift zero live (ids:=ids) (js:=ids) (by decide) (fun _ c => c) 1 h

theorem upper_five : value ids 6 F 1 5 ≤ 12 := by
  have ub : value ids 4 copies 1 5 ≤ 10 :=
    TotalMin.iff_le.mp (CopyBlocks.low.mpr ⟨4,by decide,3,by decide,split43⟩)
  rw [lift]
  omega

theorem upper_six : value ids 6 F 1 6 ≤ 8 := by
  have ub : value ids 4 copies 1 6 ≤ 6 :=
    TotalMin.iff_le.mp (CopyBlocks.low.mpr ⟨6,by decide,0,by decide,split60⟩)
  rw [lift]
  omega

theorem five (no33 : ¬One 4 q 3 3) (no52 : ¬One 4 q 2 5) :
    value ids 6 F 1 5 = 12 := by
  apply Nat.le_antisymm upper_five
  rw [lift]
  obtain ⟨a,cap,d,l,w⟩ := CopyBlocks.low.mp
    (TotalMin.iff_le.mpr (Nat.le_refl (value ids 4 (fun _ => q) 1 5)))
  have s := bound w
  rw [minimum no52] at s
  change a + 2*d ≤ value ids 4 copies 1 5 at l
  by_cases small : d ≤ 2
  · exact False.elim (no52 (Bundles.relax w small cap))
  by_cases short : d ≤ 3 ∧ a ≤ 3
  · exact False.elim (no33 (Bundles.relax w short.1 short.2))
  omega

theorem separate (no52 : ¬One 4 q 2 5) : Savings.separate ids 6 F = 14 := by
  have t := lift 0
  rw [TotalMin.zero,TotalMin.zero] at t
  rw [t]
  simp only [Savings.separate,ids,map_cons,map_nil,sum_cons,sum_nil,
    Excess.same,copies,minimum no52]
  rfl

theorem six_value (no52 : ¬One 4 q 2 5) : value ids 6 F 1 6 = 8 := by
  have d := TotalMin.duplicate ids 6 F 1 6
  rw [separate no52] at d
  change 14 ≤ value ids 6 F 1 6 + 6 at d
  have u := upper_six
  omega

theorem tight (no52 : ¬One 4 q 2 5) : Excess.Tight ids 6 F 6 := by
  apply (Jump.tight_iff (by decide)).mp
  rw [slack,separate no52,six_value no52]
  decide

theorem main (no33 : ¬One 4 q 3 3) (no52 : ¬One 4 q 2 5) :
    solo 4 q = 6 ∧ Excess.Tight ids 6 F 6 ∧ value ids 6 F 1 5 = 12 ∧
    value ids 6 F 1 6 = 8 ∧ dropAt ids 6 F 1 5 = 4 ∧ 3 < dropAt ids 6 F 1 5 := by
  have l := five no33 no52
  have r := six_value no52
  exact ⟨minimum no52,tight no52,l,r,by rw [dropAt,l,r] <;> decide,by rw [dropAt,l,r] <;> decide⟩

end ThinJump
