module
public import Layout
@[expose] public section
namespace Build
open LocalTree Tree Enumeration
open scoped Classical
noncomputable section
variable {k : Nat} (T : Grove k)
def decode (x : Reading) : Inputs T := fun i => get x (T i) (off T i.val)

theorem liftInputs (a : Inputs T) : ∃ x, decode T x = a := by
  choose f hf using fun i => onto (T i) (off T i.val) (a i)
  refine ⟨stitch T f false,?_⟩
  funext i
  exact (agree _ _ (fun _ lo hi => stitched T f false (i:=i) ⟨lo,hi⟩)).trans (hf i)

variable {T} (v : valid T)
include v
theorem interpret (x : Reading) :
    semantics T (decode T x) ((raw v).run x ∘ root T) := by
  intro i
  rw [Function.comp_apply,root_eq]
  exact eval (program T i) (raw v) (fun _ => rfl) (fun _ => rfl) x

theorem combine (x : Reading) (w : Reading) (h : semantics T (decode T x) w) (j : Fin (k+1)) :
    w j.val = true → (raw v).run x (root T j.val) = true := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro a
    apply (interpret v x j).mpr
    apply order v j w _ _ _ ((h j).mp a)
    intro u hu
    exact ih ⟨u,by omega⟩ hu

theorem disjoint (x y : Reading) :
    (∀ u ∈ (raw v).nodes, (raw v).pred u = ∅ → ¬(x u = true ∧ y u = true)) ↔
    ∀ i, (T i).disj (decode T x i) (decode T y i) := by
  rw [nodes v]
  constructor
  · intro h i
    apply (apart (program T i) x y).mpr
    intro j lo hi
    exact h j (Finset.mem_range.mpr (bound T (i:=i) ⟨lo,hi⟩))
  · intro h j hj
    obtain ⟨i,lo,hi⟩ := locate T (Finset.mem_range.mp hj)
    exact (apart (program T i) x y).mp (h i) j lo hi

theorem pack_iff (p : Nat) : (raw v).Packed p ↔ successful T p := by
  constructor
  · rintro ⟨x,h,d⟩
    exact ⟨fun i => decode T (x i),fun i => (raw v).run (x i) ∘ root T,
      fun i => ⟨interpret v _,h i⟩,fun i j ne => (disjoint v _ _).mp (d i j ne)⟩
  · rintro ⟨a,w,h,d⟩
    choose x hx using fun i => liftInputs T (a i)
    refine ⟨x,fun i => ?_,fun i j ne => ?_⟩
    · apply combine v _ (w i) _ (Fin.last k) (h i).2
      rw [hx]
      exact (h i).1
    · apply (disjoint v _ _).mpr
      rw [hx,hx]
      exact d i j ne

theorem sumEq (x : Reading) :
    (∑ u ∈ (raw v).nodes, if (raw v).pred u = ∅ then leafDebt (x u) else 0) =
      ∑ i, (T i).removed (decode T x i) := by
  rw [nodes v]
  change bill (tape T) x (off T (k+1)) = _
  let f (j : Nat) := if h : j < k+1 then
      (T ⟨j,h⟩).removed (decode T x ⟨j,h⟩) else 0
  symm
  calc
    _ = ∑ j ∈ Finset.range (k+1), f j := by
      apply Finset.sum_bij (fun i _ => i.val)
      · exact fun i _ => Finset.mem_range.mpr i.isLt
      · exact fun _ _ _ _ eq => Fin.ext eq
      · exact fun j hj => ⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_univ _,rfl⟩
      · intro i _
        simp only [f,dite_eq_left i.isLt]
    _ = _ := by
      apply Finset.sum_range_induction f (fun j => bill (tape T) x (off T j))
      · simp [off,bill]
      intro j hj
      let i : Fin (k+1) := ⟨j,hj⟩
      change bill _ _ (off T (i.val+1)) = _
      rw [next,amount (program T i)]
      simp only [f,dite_eq_left hj,decode,i]


theorem stop_iff (b : Nat) : (raw v).Stop b ↔
    ∃ (a : Inputs T) (w : Reading), semantics T a w ∧ w k = false ∧
      (∑ i, (T i).removed (a i)) ≤ b := by
  constructor
  · rintro ⟨x,h,d⟩
    rw [sumEq v] at d
    exact ⟨decode T x,(raw v).run x ∘ root T,interpret v _,h,d⟩
  · rintro ⟨a,w,h,o,d⟩
    obtain ⟨x,rfl⟩ := liftInputs T a
    refine ⟨x,?_,by rw [sumEq v]; exact d⟩
    suffices ∀ j : Fin (k+1), (raw v).run x (root T j.val) = true → w j.val = true from
      Bool.eq_false_iff.mpr fun z => Bool.false_ne_true (o.symm.trans (this (Fin.last k) z))
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro z
      apply (h j).mpr
      apply order v j _ w _ _ ((interpret v x j).mp z)
      intro u hu
      exact ih ⟨u,by omega⟩ hu

#print axioms liftInputs
#print axioms interpret
#print axioms pack_iff
#print axioms sumEq
#print axioms stop_iff
end
end Build
