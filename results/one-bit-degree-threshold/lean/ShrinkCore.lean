import ScalarCost

/- The number of original inputs is arbitrary. Rename the live cone of
   a cheapest signal and pull back arbitrary two-stage circuits. -/
namespace ShrinkCore
open List HalfFamily Cone Ports TailMin ScalarCost
variable {m n a d k H h : Nat} {q r : Bits → Bool}

def pick (n : Nat) (p : Nat → Nat) (x : Bits) : Bits :=
  (range n).map fun i => x[p i]?.getD false

theorem inside (p : Nat → Nat) (x : Bits) : pick n p x ∈ cube n := by
  simp [cube_mem,pick]

theorem at_idx (p : Nat → Nat) (x : Bits) {i : Nat} (hi : i < n) :
    (pick n p x)[i]?.getD false = x[p i]?.getD false := by
  simp [pick,hi]

def rename (n : Nat) (p : Nat → Nat) : Wire → Wire
  | .input i => if i < n then .input (p i) else .fixed false
  | w => w

theorem eval_eq (p : Nat → Nat) (C : Circuit) (x msg : Bits) :
    eval (TailTable.change (rename n p) C) x msg = eval C (pick n p x) msg := by
  apply TailTable.change_ok
  intro s w
  cases w with
  | input i =>
    by_cases u : i < n
    · simp [rename,u,Cone.read,at_idx p x u]
    · have v : (pick n p x).length ≤ i := by simpa [pick] using Nat.le_of_not_lt u
      simp [rename,u,Cone.read,getElem?_eq_none v]
  | _ => rfl

theorem pull (p : Nat → Nat) (eq : ∀ x ∈ cube m, q x = r (pick n p x))
    (w : One n r d a) : One m q d a := by
  obtain ⟨E,D,e,l,v⟩ := w
  exact ⟨TailTable.change (rename n p) E,TailTable.change (rename n p) D,
    by simpa only [TailTable.length_eq] using e,by simpa only [TailTable.length_eq] using l,
    fun x hx => by rw [eval_eq,eval_eq,v _ (inside p x),eq x hx]⟩

theorem pull_size (p : Nat → Nat) (eq : ∀ x ∈ cube m, q x = r (pick n p x)) :
    solo m q ≤ solo n r := by
  simpa using bound (pull p eq (fits (Nat.le_refl (solo n r))))

theorem shrink (k h : Nat) (sz : solo n q = H) :
    ∃ r, solo (H+1) r = H ∧ price n k h q ≤ price (H+1) k h r := by
  obtain ⟨C,b,v⟩ := solo_optimal n q
  obtain ⟨s,_,l,t⟩ := Cone.support C
  let p := fun j : Nat => s[j]?.getD 0
  let r := fun y => q (pick n (fun i => s.idxOf i) y)
  have eq : ∀ x ∈ cube n, q x = r (pick (H+1) p x) := by
    intro x hx
    let y := pick (H+1) p x
    rw [← v x hx]
    unfold r
    rw [← v _ (inside _ _)]
    apply t
    intro i hi
    by_cases u : i < n
    · have c : s.idxOf i < s.length := idxOf_lt_length_of_mem hi
      have z : p (s.idxOf i) = i := by simp [p,getElem?_eq_getElem c,getElem_idxOf c]
      rw [at_idx _ _ u,at_idx _ _ (show s.idxOf i < H+1 by omega),z]
    · have j : x.length ≤ i := by rw [(cube_mem _ _).mp hx]; omega
      have z : (pick n (fun i => s.idxOf i) y).length ≤ i := by simp [pick];omega
      rw [getElem?_eq_none j,getElem?_eq_none z]
  have l1 := pull_size p eq
  have l2 : solo (H+1) r ≤ solo n q := pull_size (fun i => s.idxOf i) (fun _ _ => rfl)
  obtain ⟨a,c,d,_,w,z⟩ := pair (H+1) k h r
  exact ⟨r,by omega,ScalarCost.iff_le.mpr ⟨a,c,d,Nat.le_of_eq z,pull p eq w⟩⟩

theorem center (k : Nat) (sz : solo n q = h+1) (big : 1 ≤ h) :
    ∃ r, solo n r = h+1 ∧ r (CenterPlan.base n) = false ∧ price n k h q ≤ price n k h r := by
  by_cases z : q (CenterPlan.base n) = false
  · exact ⟨q,sz,z,Nat.le_refl _⟩
  have sn := (PairFlip.solo_neg (show 0 < solo n q by omega)
    (PairFlip.neg_pos (by omega))).trans sz
  refine ⟨PairFlip.neg q,sn,by simp [PairFlip.neg,show q (CenterPlan.base n) = true by cases e : q (CenterPlan.base n) <;> simp_all],?_⟩
  obtain ⟨a,c,d,_,w,eq⟩ := pair n k h (PairFlip.neg q)
  have p := bound w
  obtain ⟨E,D,b,l,v⟩ := w
  obtain ⟨K,m,u⟩ := PairFlip.mirror D
  apply ScalarCost.iff_le.mpr
  refine ⟨a,c,d,Nat.le_of_eq eq,E,K,b,by omega,?_⟩
  intro x hx
  rw [u,v x hx,PairFlip.neg,Bool.not_not]

end ShrinkCore
