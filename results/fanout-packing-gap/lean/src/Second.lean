module
public import Pair
@[expose] public section
namespace Pairing
open Finset
open scoped Classical
variable {p h : Nat}

theorem sortPairs (d : Fin p → Nat) (u : Fin p → Nat) (inj : Function.Injective u) :
    ∃ (a c : Nat → Nat) (l : Fin p → Bool), (∀ j, c j ≤ a j) ∧
      (∀ i, d i = if l i then a (u i / 2) else c (u i / 2)) ∧
      ∀ i k, u i / 2 = u k / 2 → l i = l k → i = k := by
  have ex : ∃ e : Nat → Nat, ∀ i, e (u i) = d i := by
    obtain ⟨e,he⟩ := inj.surjective_comp_right d
    exact ⟨e,fun i => congrFun he i⟩
  obtain ⟨e,he⟩ := ex
  let large := fun j => e (2*j) ≥ e (2*j+1)
  let l := fun i => decide (large (u i/2) ↔ u i % 2 = 0)
  refine ⟨fun j => max (e (2*j)) (e (2*j+1)),fun j => min (e (2*j)) (e (2*j+1)),
    l,fun j => by dsimp; omega,?_,?_⟩
  · intro i
    simp only [l,decide_eq_true_eq,large]
    have eq := he i
    by_cases even : u i % 2 = 0
    · rw [show 2*(u i/2) = u i by omega]
      split <;> omega
    · rw [show 2*(u i/2)+1 = u i by omega]
      split <;> omega
  · intro i k eq same
    simp only [l,eq,decide_eq_decide] at same
    apply inj
    by_cases z : large (u k/2) <;> simp [z] at same <;> omega


theorem ranks (d : Fin p → Nat)
    (cnt : ∀ t, (univ.filter (fun i => d i < t)).card ≤ t) :
    ∃ f : Fin p → Nat, Function.Injective f ∧ (∀ i, f i < p) ∧ ∀ i, f i ≤ d i := by
  let c := fun j => if h : j < p then d ⟨j,h⟩ + 1 else 0
  have fit : Fits c (range p) := by
    intro s
    apply le_trans _ (cnt s)
    let S := (range p).filter (fun j => c j ≤ s)
    have sub : S ⊆ (univ.filter (fun i => d i < s)).image Fin.val := by
      intro j hj
      obtain ⟨mem,ok⟩ := mem_filter.mp hj
      have lt := mem_range.mp mem
      simp only [c,dite_eq_left lt] at ok
      exact mem_image.mpr ⟨⟨j,lt⟩,mem_filter.mpr ⟨mem_univ _,ok⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le
  obtain ⟨g,low,inj⟩ := seats _ _ fit
  have mem (i : Fin p) := mem_range.mpr i.isLt
  refine ⟨fun i => g i.val,fun i j h => Fin.ext (inj (mem i) (mem j) h),
    fun i => by simpa using (low i.val (mem i)).2,?_⟩
  intro i
  exact Nat.le_of_lt_succ (by simpa [c] using (low i.val (mem i)).1)

theorem second (d u : Fin p → Nat) (inj : Function.Injective u) (size : ∀ i, u i < 2*h) :
    ∃ (b : Fin p → Bool) (f : Fin p → Nat), Rank.Assigned d b ∧
      (∀ i, b i = false → d i < 2*h) ∧ Function.Injective f ∧ (∀ i, f i < p) ∧
      ∀ i, (if b i then 0 else d i) + f i ≤ h+u i/2 := by
  obtain ⟨a,c,l,le,eq,uniq⟩ := sortPairs d u inj
  obtain ⟨L,sl,R,sr,hl,hr,counts⟩ := twoRows h a c (fun i _ => le i)
  let j := fun i => u i / 2
  have mem (i) : j i ∈ range h := mem_range.mpr (by unfold j; have := size i; omega)
  let b := fun i => if l i then decide (j i ∈ L) else decide (j i ∈ R)
  let pay := fun i => if b i then 0 else d i
  let low := fun t => univ.filter (fun i => h+j i < t + pay i)
  have total (t : Nat) : (low t).card ≤ t := by
    apply le_trans _ (counts t)
    rw [← card_filter_add_card_filter_not (s:=low t) (fun i => l i = true)]
    apply Nat.add_le_add
    · apply card_le_card_of_injOn j
      · intro i hi
        obtain ⟨hi,li⟩ := mem_filter.mp hi
        have z := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem i,by simpa [pay,b,li,eq i,j] using z⟩
      · intro i hi k hk e
        exact uniq _ _ e ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    · apply card_le_card_of_injOn j
      · intro i hi
        obtain ⟨hi,li⟩ := mem_filter.mp hi
        have z := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem i,by simpa [pay,b,li,eq i,j] using z⟩
      · intro i hi k hk e
        exact uniq _ _ e ((Bool.eq_false_iff.mpr (mem_filter.mp hi).2).trans
          (Bool.eq_false_iff.mpr (mem_filter.mp hk).2).symm)

  have pays (i) : pay i ≤ h+j i := by
    by_contra! gt
    have m : i ∈ low 0 := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have := card_pos.mpr ⟨i,m⟩
    have := total 0
    omega
  obtain ⟨f,fi,fl,fb⟩ := ranks (fun i => h+j i-pay i) (by
    intro t
    apply le_trans _ (total t)
    apply card_le_card
    intro i hi
    obtain ⟨memi,w⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨memi,by omega⟩)
  refine ⟨b,f,?_,?_,fi,fl,?_⟩
  · obtain ⟨x,hx,ix⟩ := seats _ _ hl
    obtain ⟨y,hy,iy⟩ := seats _ _ hr
    let w := fun i => if l i then x (j i) else h+y (j i)
    have good (i) (bi : b i = true) :
        w i < d i ∧ w i < 2*h ∧ (w i < h ↔ l i = true) := by
      rw [eq]
      cases li : l i with
      | true =>
        simp [b,li] at bi
        obtain ⟨lt,sz⟩ := hx _ bi
        have := (card_le_card sl).trans (card_range h).le
        simp only [w,li,ite_true]
        change x (j i) < a (j i) ∧ _
        exact ⟨lt, by omega, iff_of_true (by omega) trivial⟩
      | false =>
        simp [b,li] at bi
        obtain ⟨lt,sz⟩ := hy _ bi
        have := (card_le_card sr).trans (card_range h).le
        simp only [w,li,Bool.false_eq_true,ite_false]
        change h+y (j i) < c (j i) ∧ _
        exact ⟨by omega, by omega, iff_of_false (by omega) id⟩
    refine ⟨fun i => if b i then w i else 2*h+i.val,?_,?_⟩
    · intro i k eqw
      change (if b i then w i else 2*h+i.val) = (if b k then w k else 2*h+k.val) at eqw
      split_ifs at eqw with bi bk bk
      · have same : l i = l k := by
          apply Bool.eq_iff_iff.mpr
          rw [← (good i bi).2.2,← (good k bk).2.2,eqw]
        apply uniq i k _ same
        cases li : l i <;> simp [w,← same,li] at eqw <;> simp [b,← same,li] at bi bk
        · exact iy bi bk eqw
        · exact ix bi bk eqw
      · have := (good i bi).2.1
        omega
      · have := (good k bk).2.1
        omega
      · omega
    · intro i bi
      simpa only [ite_eq_left bi] using (good i bi).1
  · intro i bi
    have hi := pays i
    simp [pay,bi] at hi
    have := mem_range.mp (mem i)
    omega
  · intro i
    have ht := fb i
    have := pays i
    change pay i + f i ≤ h+j i
    omega

#print axioms ranks
#print axioms second
end Pairing
