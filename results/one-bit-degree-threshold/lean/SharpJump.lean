import TaggedBlocks
import PortCap
import PortStep

/- A sharp bound for a jump ending at the duplication lower bound.
   Gates have arbitrary binary truth tables. h indexes h -> h+1. -/
namespace SharpJump
open List HalfFamily Cone Ports Bundles TotalMin Excess Jump
variable {V : Type} {n k h b : Nat} {ids : List V} {f : V → Bits → Bool}

def MinimalSupport (n : Nat) (a : Bits → Bool) :=
  ∃ s : List Nat, s.Nodup ∧ s.length = TailMin.solo n a + 1 ∧
    ∀ i ∈ s, TagList.Sensitive n a i

def Different (ids : List V) (n : Nat) (f : V → Bits → Bool) :=
  ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∃ x ∈ cube n, f i x ≠ f j x

theorem upper (many : 2 ≤ ids.length) (tight : Tight ids n f (h+1))
    (one : ∃ i ∈ ids, MinimalSupport n (f i)) :
    dropAt ids n f 1 h ≤ (ids.length-1)*((h+2)/2) := by
  obtain ⟨i,hi,s,nd,len,live⟩ := one
  exact KeepChild.bound many hi s nd live len tight

/-- The two parts differ in size by at most one. -/
def halves (n : Nat) := [(range n).take (n/2),(range n).drop (n/2)]

theorem valid (nn : 2 ≤ n) :
    Family (halves n) n ∧ 2 ≤ (halves n).length ∧ PairEnd.Shortest (halves n) (n/2) := by
  have flat : (halves n).flatten = range n := by simp only [halves,flatten_cons,flatten_nil,append_nil,take_append_drop]
  have a : ((range n).take (n/2)).length = n/2 := by rw [length_take,length_range];omega
  have c : ((range n).drop (n/2)).length = n-n/2 := by rw [length_drop,length_range]
  refine ⟨⟨by rw [flat];exact nodup_range,fun i hi => mem_range.mp (flat ▸ hi),
    by rw [flat,length_range],?_,by simp [halves]⟩,Nat.le_refl _,⟨_,mem_cons_self,a⟩,?_⟩
  · intro y hy
    apply length_pos_iff.mp
    simp only [halves,mem_cons,not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl <;> omega
  · intro y hy
    simp only [halves,mem_cons,not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl <;> omega

/-- Every h >= 0 and every k >= 2. In these examples the k outputs
    are distinct, and each one individually attains its support bound. -/
theorem attain (k h : Nat) (many : 2 ≤ k) :
    ∃ F : Nat → Bits → Bool,
      Different (range k) (h+2+k) F ∧
      (∀ i ∈ range k, MinimalSupport (h+2+k) (F i)) ∧
      Tight (range k) (h+2+k) F (h+1) ∧
      dropAt (range k) (h+2+k) F 1 h = (k-1)*((h+2)/2) := by
  let p := halves (h+2)
  obtain ⟨s,m,mn⟩ := valid (n:=h+2) (by omega)
  let F := TagList.add (target p) (range k)
  have z := TaggedBlocks.grounded s
  have ne : range k ≠ [] := range_ne_nil.mpr (by omega)
  have tight := TaggedBlocks.tight s (ids:=range k) nodup_range (by simpa using many)
  have last := TaggedBlocks.terminal s nodup_range ne m mn
  rw [length_range] at last tight
  refine ⟨F,?_,?_,tight,last⟩
  · intro i hi j _ diff
    have a := TagList.distinct z hi diff
    rw [length_range] at a
    exact a
  · intro i hi
    have sz := TaggedBlocks.single s nodup_range hi
    obtain ⟨w,nd,len,live⟩ := TagList.support s.distinct (TaggedBlocks.responsive s) hi
    rw [length_range] at sz live
    rw [s.full] at len
    exact ⟨w,nd,by unfold F p;rw [len,sz],live⟩

theorem wide (enough : h ≤ b) :
    dropAt ids n f b h ≤ ids.length-1 := by
  have eq : value ids n f b h = value ids n f (b+1) h := by
    rw [PortCap.cap ids n f b h,PortCap.cap ids n f (b+1) h,
      Nat.min_eq_right enough,Nat.min_eq_right (show h ≤ b+1 by omega)]
  have a := PortStep.width_gain ids n f b h
  rw [eq,Nat.sub_self,Nat.add_zero] at a
  exact a

end SharpJump
