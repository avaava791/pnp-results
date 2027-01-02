module
public import Attain
@[expose] public section
open LocalTree Tree Profile
open scoped Classical
noncomputable section
namespace Enumeration
variable {n k p r b : Nat}

def bundle : Nat → Tree
  | 0 => .leaf
  | m+1 => .either (bundle m) .leaf

theorem wired (i : Fin n) (m : Nat) :
    ∃ x : Sig n r b, Enc Fin.val i (bundle m) x := by
  induction m with
  | zero => exact ⟨_,.base⟩
  | succ m ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨_,.step false hx .base⟩

theorem bundlePrice (m : Nat) (v : Reading) :
    (bundle m).price b v = min b (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bundle,price,ih]
    omega

theorem capacity (m : Nat) (v : Fin p → Reading) (a : Bits p)
    (h : Able (bundle m) v a) :
    (Finset.univ.filter (fun i => a i = true)).card ≤ m+1 := by
  induction m generalizing a with
  | zero =>
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact (leaf_iff v a).mp h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  | succ m ih =>
    obtain ⟨f,l,u⟩ := (either_iff (bundle m) .leaf v a).mp h
    let L := Finset.univ.filter (fun i => (a i && f i) = true)
    let R := Finset.univ.filter (fun i => (a i && !(f i)) = true)
    have left : L.card ≤ m+1 := ih _ l
    have right : R.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact (leaf_iff v _).mp u i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have sub : Finset.univ.filter (fun i => a i = true) ⊆ L ∪ R := by
      intro i hi
      have ai := (Finset.mem_filter.mp hi).2
      cases fi : f i <;> simp [L,R,ai,fi]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le L R).trans
      (Nat.add_le_add left right))

theorem seed (k m : Nat) : feasible k (m+1) (m+1) := by
  have inj : Function.Injective (Fin.val : Fin (k+1) → Nat) := fun _ _ => Fin.ext
  apply (realize inj).mpr
  refine ⟨fun _ => bundle m,fun i => wired i m,?_,?_,?_⟩
  · let v : Fin (m+1) → Reading := fun _ _ => true
    refine ⟨v,fun _ => rfl,fun i => ?_⟩
    obtain ⟨x,h,d⟩ := (bundle m).assigned_witnesses v (fun _ => true)
      ⟨Fin.val, fun _ _ => Fin.ext, fun j _ => by
        simpa only [bundlePrice,Nat.min_self] using j.isLt⟩
    exact ⟨x,d,h⟩
  · rintro ⟨v,out,h⟩
    have z := capacity m v _ (h (Fin.last k))
    simp only [out,Finset.filter_true,Finset.card_univ,Fintype.card_fin] at z
    omega
  · intro v off
    have h := Finset.univ.sum_erase_add
      (fun i : Fin (k+1) => if v i.val then 0 else (bundle m).price (m+1) v)
      (Finset.mem_univ (Fin.last k))
    rw [← h,off,bundlePrice]
    simp

theorem nonempty (k r : Nat) (pos : 0 < r) : r ≤ M k r := by
  cases r with
  | zero => omega
  | succ m =>
    apply Nat.le_findGreatest _ (seed k m)
    unfold bound
    rw [Nat.add_mul,Nat.one_mul]
    omega

#print axioms capacity
#print axioms seed
#print axioms nonempty
end Enumeration
end
