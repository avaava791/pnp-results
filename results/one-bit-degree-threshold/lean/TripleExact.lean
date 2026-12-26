import TripleLower
import TriplePrice
import FiveExact
import SixParity
import MaxAffine

/- All budgets, all positive block sizes, all input counts. -/
namespace TripleExact
open List HalfFamily Cone TripleSpec ScalarCost Jump
variable {n k h H : Nat} {A B C : List Nat}

def cost (x y z k h : Nat) : Nat :=
  if x+y+z ≤ h then x+y+z
  else if h < z-1 then h + k*(x+y+z-h)
  else if h < z+x-1 then z-1 + k*(x+y+1)
  else min (z-1 + k*(x+y+1)) (z+x-1 + k*(x+y))

theorem curve (s : Setting n A B C) (ab : A.length ≤ B.length) (bc : B.length ≤ C.length)
    (k h : Nat) (many : 2 ≤ k) :
    price n k h (q A B C) = cost A.length B.length C.length k h :=
  TriplePrice.curve s ab bc (TripleLower.exact_size s)
    (TripleLower.lower (TripleMix.shape s) ab bc) k h many

theorem jump (s : Setting n A B C) (ab : A.length ≤ B.length) (bc : B.length ≤ C.length)
    (k : Nat) (many : 2 ≤ k) :
    price n k (A.length+B.length+C.length-1) (q A B C) -
      (A.length+B.length+C.length) = (k-1)*(A.length+B.length)+min A.length k - 1 :=
  TriplePrice.jump s ab bc (TripleLower.exact_size s)
    (TripleLower.lower (TripleMix.shape s) ab bc) k many

theorem zero (n : Nat) (A B C : List Nat) : q A B C (CenterPlan.base n) = false := by
  have v : ∀ s, Cut.xorOn (CenterPlan.base n) s = false := by
    intro s
    induction s <;> simp_all [Cut.xorOn,CenterPlan.base_bit]
  simp [q,v]

theorem tagged (s : Setting n A B C) (ab : A.length ≤ B.length) (bc : B.length ≤ C.length)
    (many : 2 ≤ k) (sum : A.length+B.length+C.length = H) :
    let F := TagList.add (q A B C) (range k)
    SharpJump.Different (range k) (n+k) F ∧ Excess.Tight (range k) (n+k) F H ∧
    (∀ h, TotalMin.value (range k) (n+k) F 1 h = cost A.length B.length C.length k h + k) ∧
    dropAt (range k) (n+k) F 1 (H-1) = (k-1)*(A.length+B.length)+min A.length k - 1 := by
  have sz := (TripleLower.exact_size s).trans sum
  have b := length_pos_iff.mpr s.a
  have pos : H-1+1 = H := by omega
  have z := zero n A B C
  obtain ⟨d,t,_,_,j⟩ := realize _ many (sz.trans pos.symm) z
  rw [pos] at t j
  refine ⟨d,t,?_,j.trans (by rw [← sum]; exact jump s ab bc k many)⟩
  have on : ∃ x ∈ cube n, q A B C x = true := by
    apply Classical.byContradiction
    intro no
    have l : TailMin.solo n (q A B C) ≤ 0 := by
      apply TailMin.solo_le (D:=⟨[],.fixed false⟩)
      intro x hx
      exact (Bool.eq_false_iff.mpr (fun a => no ⟨x,hx,a⟩)).symm
    omega
  intro h
  have v := TagList.lift z on (ids:=range k) nodup_range (Subset.refl _) 1 h
  rw [length_range] at v
  exact v.trans (congrArg (· + k) (curve s ab bc k h many))

theorem six_table : q [0,1] [2,3] [4,5] = SixParity.q := by
  funext x
  let a := x[0]?.getD false ^^ x[1]?.getD false
  let b := x[2]?.getD false ^^ x[3]?.getD false
  let c := x[4]?.getD false ^^ x[5]?.getD false
  simp only [q,Cut.xorOn,Bool.xor_false,SixParity.q]
  change ((a ^^ c) && (b ^^ c)) = ((a ^^ c) && !(a ^^ b))
  cases a <;> cases b <;> cases c <;> rfl

theorem six_setting : Setting 6 [0,1] [2,3] [4,5] := by
  refine ⟨by decide,?_,by decide,by decide,by decide⟩
  intro i hi
  simp at hi
  omega

theorem six_witness (many : 2 ≤ k) :
    let F := TagList.add SixParity.q (range k)
    SharpJump.Different (range k) (6+k) F ∧ Excess.Tight (range k) (6+k) F 6 ∧
    TotalMin.value (range k) (6+k) F 1 5 = 3+5*k ∧
    TotalMin.value (range k) (6+k) F 1 6 = 6+k ∧
    dropAt (range k) (6+k) F 1 5 = 4*k-3 := by
  obtain ⟨d,t,c,j⟩ := tagged six_setting (by decide) (by decide) many (H:=6) rfl
  rw [six_table] at d t c j
  have lo := c 5
  have hi := c 6
  simp only [length_cons,length_nil,cost] at lo hi
  change _ = min (1+k*5) (3+k*4) + k at lo
  change _ = 6+k at hi
  change _ = (k-1)*4 + min 2 k - 1 at j
  exact ⟨d,t,lo.trans (by omega),hi,j.trans (by omega)⟩

theorem maximum_six (many : 2 ≤ k) : Maximum.maximum 6 k = 4*k-3 := by
  obtain ⟨_,_,_,_,j⟩ := six_witness many
  have hi := FiveExact.six_upper many
  have lo := Maximum.upper (range k) (6+k) (TagList.add SixParity.q (range k)) 5
  rw [length_range,j] at lo
  change 4*k-3 ≤ Maximum.maximum 6 k at lo
  omega

end TripleExact
