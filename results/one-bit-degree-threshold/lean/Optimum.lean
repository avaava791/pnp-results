import Upper
import Refine

namespace Cut
open List GatePartition
variable {V : Type}
noncomputable section
open scoped Classical

/-- The combinatorial certificate can always be chosen with exactly b groups. -/
theorem lower_exact {P : Plan V} {n b : Nat} {own : V → List Nat} {t : V → Nat}
    {ids : List V} (blk : Blocks ids own n) (pos : ∀ i ∈ ids, 0 < t i)
    (hi : b ≤ ids.length) (valid : Fits P n ids own t b) :
    ∃ z, groupsOf ids b z ∧ (ids.flatMap own).length + price t z ≤ cost P ids + b := by
  obtain ⟨p,pr,len,ne,ineq⟩ := lower blk pos valid
  obtain ⟨z,pz,eq,nz,le⟩ := refine_price p b t ne len (by rw [pr.length_eq]; exact hi)
  exact ⟨z,⟨pz.trans pr,eq,nz⟩,by omega⟩

/-- Any feasible general Boolean bank and private circuits are dominated
    in total gate count by a bank and private circuits compiled using XOR. -/
theorem replace {P : Plan V} {n b : Nat} {own : V → List Nat} {t : V → Nat}
    {ids : List V} (blk : Blocks ids own n) (pos : ∀ i ∈ ids, 0 < t i)
    (hi : b ≤ ids.length) (valid : Fits P n ids own t b) :
    ∃ Q : Plan V, Fits Q n ids own t b ∧ ViaXor Q ids ∧ cost Q ids ≤ cost P ids := by
  obtain ⟨z,gp,h⟩ := lower_exact blk pos hi valid
  have fit : ∀ i ∈ ids, t i ≤ (own i).length := by
    obtain ⟨_,_,m,_,_,miss⟩ := valid
    exact fun i hv => Nat.le_trans (miss i hv) (length_filter_le _ _)
  obtain ⟨Q,v,x,eq⟩ := upper blk pos fit gp
  exact ⟨Q,v,x,by omega⟩

def Cheapest (ids : List V) (b : Nat) (t : V → Nat) (z : List (List V)) :=
  groupsOf ids b z ∧ ∀ p, groupsOf ids b p → price t z ≤ price t p

theorem cheapest_exists {ids : List V} {b : Nat} (lo : 0 < b) (hi : b ≤ ids.length)
    (t : V → Nat) : ∃ z, Cheapest ids b t z := by
  have descent : ∀ h : Nat, ∀ p, groupsOf ids b p → price t p = h →
      ∃ z, Cheapest ids b t z := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro p gp eq
      by_cases better : ∃ y, groupsOf ids b y ∧ price t y < h
      · obtain ⟨y,gy,cheaper⟩ := better
        exact ih _ cheaper y gy rfl
      refine ⟨p,gp,?_⟩
      intro y gy
      rw [eq]
      exact Nat.le_of_not_lt (fun lt => better ⟨y,gy,lt⟩)
  have nids : ids ≠ [] := length_pos_iff.mp (Nat.lt_of_lt_of_le lo hi)
  obtain ⟨z,pr,lz,nz,_⟩ := refine_price [ids] b t (by simpa using nids)
    lo (by simpa using hi)
  exact descent _ z ⟨by simpa using pr,lz,nz⟩ rfl

/-- Exact optimum over arbitrary fan-in-two Boolean circuits with a
    designated bank. At least one fixed sufficiently frequent message
    must leave t i own inputs irrelevant at each private output i. -/
theorem optimum {ids : List V} {own : V → List Nat} {n b : Nat}
    {t : V → Nat} (blk : Blocks ids own n) (pos : ∀ i ∈ ids, 0 < t i)
    (fit : ∀ i ∈ ids, t i ≤ (own i).length) (lo : 0 < b) (hi : b ≤ ids.length) :
    ∃ z, Cheapest ids b t z ∧ ∃ P : Plan V, Fits P n ids own t b ∧ ViaXor P ids ∧
      cost P ids + b = (ids.flatMap own).length + price t z ∧
      ∀ Q : Plan V, Fits Q n ids own t b → cost P ids ≤ cost Q ids := by
  obtain ⟨z,h⟩ := cheapest_exists lo hi t
  obtain ⟨P,v,x,eq⟩ := upper blk pos fit h.1
  refine ⟨z,h,P,v,x,eq,?_⟩
  intro Q valid
  obtain ⟨p,gp,l⟩ := lower_exact blk pos hi valid
  have a := h.2 p gp
  omega

theorem uniform_bound {P : Plan V} {n b d : Nat} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (pos : 0 < d) (hi : b ≤ ids.length)
    (valid : Fits P n ids own (fun _ => d) b) (q : Nat) :
    (ids.flatMap own).length + d*(2*q*ids.length) ≤
      cost P ids + b + d*(b*q*(q+1)) := by
  obtain ⟨p,⟨pr,len,_⟩,a⟩ := lower_exact blk (fun _ _ => pos) hi valid
  have h := uniform p q d
  rw [pr.length_eq,len] at h
  omega

end
end Cut
