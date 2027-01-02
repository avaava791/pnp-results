module
public import Spread
@[expose] public section
namespace Spread
open Upper

theorem total {xs : List Nat} {n : Nat} (r : Run 7 n xs) : xs.sum ≤ 12*n := by
  obtain ⟨len,_,est⟩ := invariant r
  have h := est xs.length le_rfl
  rw [List.take_length,len] at h
  simp only [cap,H] at h
  omega

theorem narrow {xs : List Nat} {n : Nat} (r : Run 7 n xs) (near : 12*n ≤ xs.sum+1) :
    Width xs (if xs.sum = 12*n then 4 else 7) ∧ ¬Split5 xs := by
  induction r with
  | start =>
    constructor
    · intro i hi j hj
      rw [(List.mem_replicate.mp hi).2,(List.mem_replicate.mp hj).2]
      omega
    · rintro ⟨u,_,_,h⟩
      have := (List.mem_replicate.mp h).2
      omega
  | @step n rs ys prev legal perm ord ih =>
    have sz : rs.length = 7 := by simpa only [List.length_map] using (invariant prev).1
    have sums : ys.sum = (rs.map Row.old).sum + (rs.map Row.pay).sum := by
      rw [← perm.sum_eq]
      exact List.sum_map_add
    have upper := total prev
    have high : 11 ≤ (rs.map Row.pay).sum := by omega
    have pay : (rs.map Row.pay).sum ≤ 12 := by
      obtain ⟨v,h,le⟩ := budget legal sz high
      have cmp := monotone le
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> simp at cmp <;> omega
    have old := (ih (by omega)).1
    obtain ⟨_,w,no⟩ := step sz legal (invariant prev).2.1 high
      (by split <;> omega) (by split <;> omega) old (by intro; split <;> omega)
    constructor
    · intro i hi j hj
      have cmp := w i (perm.mem_iff.mpr hi) j (perm.mem_iff.mpr hj)
      split_ifs at * <;> omega
    · rintro ⟨u,h,lo,hi⟩
      exact no ⟨u,fun i h' => h i (perm.mem_iff.mp h'),perm.mem_iff.mpr lo,perm.mem_iff.mpr hi⟩
#print axioms narrow
end Spread
