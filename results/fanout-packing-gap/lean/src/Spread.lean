module
public import Resolution
@[expose] public section
namespace Spread
open Upper

def masks : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | i, n+1 => (masks (i+1) n).map (List.cons 0) ++ (masks i n).map (List.cons i)

theorem envelope {rs : List Row} {i : Nat} (h : Legal i rs) :
    ∃ v ∈ masks i rs.length, List.Forall₂ (· ≤ ·) (rs.map Row.pay) v := by
  induction rs generalizing i with
  | nil => exact ⟨[],by simp [masks],.nil⟩
  | cons r rs ih =>
    rw [Legal] at h
    rw [List.length_cons,masks,List.map_cons]
    split at h
    · obtain ⟨v,hv,le⟩ := ih h.2
      exact ⟨0::v,List.mem_append_left _ (List.mem_map.mpr ⟨_,hv,rfl⟩),.cons h.1.le le⟩
    · obtain ⟨v,hv,le⟩ := ih h.2
      exact ⟨i::v,List.mem_append_right _ (List.mem_map.mpr ⟨_,hv,rfl⟩),.cons h.1 le⟩

theorem top : (masks 0 7).filter (fun v => 11 ≤ v.sum) =
    [[0,0,0,0,4,4,4],[0,0,0,3,0,4,4],[0,0,0,3,3,3,3],[0,0,2,0,3,3,3]] := by decide

theorem monotone {x y : List Nat} (le : List.Forall₂ (· ≤ ·) x y) : x.sum ≤ y.sum := by
  induction le with
  | nil => exact le_rfl
  | cons h _ ih => exact Nat.add_le_add h ih

theorem budget {rs : List Row} (ok : Legal 0 rs) (sz : rs.length = 7)
    (total : 11 ≤ (rs.map Row.pay).sum) :
    ∃ v ∈ [[0,0,0,0,4,4,4],[0,0,0,3,0,4,4],[0,0,0,3,3,3,3],[0,0,2,0,3,3,3]],
      List.Forall₂ (· ≤ ·) (rs.map Row.pay) v := by
  obtain ⟨v,hv,le⟩ := envelope ok
  rw [sz] at hv
  rw [← top]
  exact ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true (total.trans (monotone le))⟩,le⟩

def Width (xs : List Nat) (w : Nat) := ∀ i ∈ xs, ∀ j ∈ xs, i ≤ j+w

def Split5 (ys : List Nat) := ∃ u, (∀ i ∈ ys, i = u ∨ i = u+5) ∧ u ∈ ys ∧ u+5 ∈ ys

theorem noSplit {ys : List Nat} {x y : Nat} (hx : x ∈ ys) (hy : y ∈ ys)
    (upper : ∀ i ∈ ys, i ≤ x+4) (lower : ∀ i ∈ ys, y ≤ i+4)
    (cross : x ≤ y+4) : ¬Split5 ys := by
  rintro ⟨u,h,lo,hi⟩
  have := upper _ hi
  have := lower _ lo
  have := h _ hx
  have := h _ hy
  omega

theorem seven {rs : List Row} (sz : rs.length = 7) :
    ∃ a b c d e f g, rs = [a,b,c,d,e,f,g] := by
  obtain ⟨a,l0,rfl,sz0⟩ := List.length_eq_succ_iff.mp sz
  obtain ⟨b,l1,rfl,sz1⟩ := List.length_eq_succ_iff.mp sz0
  obtain ⟨c,l2,rfl,sz2⟩ := List.length_eq_succ_iff.mp sz1
  obtain ⟨d,l3,rfl,sz3⟩ := List.length_eq_succ_iff.mp sz2
  obtain ⟨e,l4,rfl,sz4⟩ := List.length_eq_succ_iff.mp sz3
  obtain ⟨f,l5,rfl,sz5⟩ := List.length_eq_succ_iff.mp sz4
  obtain ⟨g,l6,rfl,sz6⟩ := List.length_eq_succ_iff.mp sz5
  rw [List.length_eq_zero_iff.mp sz6]
  exact ⟨a,b,c,d,e,f,g,rfl⟩

theorem step {rs : List Row} (sz : rs.length = 7) (ok : Legal 0 rs)
    (ord : Desc (rs.map Row.old)) (tot : 11 ≤ (rs.map Row.pay).sum)
    {w : Nat} (small : w ≤ 7) (lb : 4 ≤ w)
    (old : Width (rs.map Row.old) w)
    (limit : (rs.map Row.pay).sum < 12 → w = 4) :
    (rs.map Row.pay).sum ≤ 12 ∧
    Width (rs.map Row.next) (if (rs.map Row.pay).sum = 12 then w else 7) ∧
    ¬Split5 (rs.map Row.next) := by
  obtain ⟨v,hv,le⟩ := budget ok sz tot
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ := seven sz
  have span := old a.old (by simp) g.old (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Desc,List.pairwise_cons,List.forall_mem_cons] at ord tot limit ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl <;>
    simp only [List.map_cons,List.map_nil,List.forall₂_cons] at le <;>
    refine ⟨by omega,?_,?_⟩
  all_goals
    first
    | apply noSplit (x:=a.next) (y:=g.next) (by simp) (by simp)
      all_goals simp [Row.next] ; omega
    | unfold Width
      simp [Row.next]
      split <;> omega
#print axioms top
#print axioms step
end Spread
