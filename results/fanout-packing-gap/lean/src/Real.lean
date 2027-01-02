module
public import Profiles
@[expose] public section

namespace DAG
open LocalTree LocalTree.Tree

/-- Only actual source occurrences can violate local disjointness.
    The same wire may be read by any number of rows. -/
theorem Expr.disj_fill (t : Expr) (x y : Reading)
    (sep : ∀ u, 0 < t.useAt u → ¬(x u = true ∧ y u = true)) :
    t.erase.disj (t.fill x) (t.fill y) := by
  induction t with
  | source i => exact sep i (by simp [useAt,weight])
  | wire => exact True.intro
  | label _ _ ih => exact ih (by simpa [useAt,weight] using sep)
  | join op l r hl hr =>
    have a := hl (fun i h => sep i (Nat.add_pos_left h _))
    have b := hr (fun i h => sep i (Nat.add_pos_right _ h))
    cases op <;> exact ⟨a,b⟩

/-- Agreement on the wires a tree can read suffices for every local input. -/
theorem Expr.holds_iff (t : Expr) {P : Nat → Prop} (safe : t.safe P)
    {v w : Reading} (same : ∀ u, P u → v u = w u) (z : t.erase.Input) :
    t.erase.holds v z ↔ t.erase.holds w z := by
  induction t with
  | source => exact Iff.rfl
  | wire i => exact iff_of_eq (congrArg (· = true) (same i safe))
  | label _ _ ih => exact ih safe z
  | join op l r hl hr =>
    cases op
    · exact or_congr (hl safe.1 z.1) (hr safe.2 z.2)
    · exact and_congr (hl safe.1 z.1) (hr safe.2 z.2)

namespace Graph

/-- A mask requests a true root, but does not prohibit an extra true root.
    Actual evaluation of the glued inputs can only increase the asserted bits. -/
theorem packed_iff (G : Graph) (p : Nat) :
    G.Packed p ↔ ∃ v : Fin p → Reading, (∀ i, v i G.out = true) ∧
      ∀ j ∈ G.roots, Profile.Able (G.tree j).erase v (fun i => v i j) := by
  constructor
  · rintro ⟨x,out,sep⟩
    refine ⟨fun i => G.run (x i),out,fun j hj =>
      ⟨fun i => (G.tree j).fill (x i),?_,fun i h => (G.semantics (x i) j).mpr h⟩⟩
    intro i k ne
    apply Expr.disj_fill
    intro u used
    have h := G.roots.sum_erase_add (fun q => (G.tree q).useAt u) hj
    rw [G.uses] at h
    split at h
    · rename_i source
      exact sep i k ne u source.1 source.2
    · omega
  · rintro ⟨v,out,able⟩
    have get (j : Nat) : ∃ x : Fin p → (G.tree j).erase.Input, j ∈ G.roots →
        (∀ i k, i ≠ k → (G.tree j).erase.disj (x i) (x k)) ∧
        ∀ i, v i j = true → (G.tree j).erase.holds (v i) (x i) := by
      by_cases hj : j ∈ G.roots
      · obtain ⟨x,h⟩ := able j hj
        exact ⟨x,fun _ => h⟩
      · exact ⟨fun _ => (G.tree j).erase.full,fun h => (hj h).elim⟩
    choose y hy using get
    choose x hx using fun i => G.glue (fun j => y j i)
    refine ⟨x,fun i => ?_,?_⟩
    · suffices ∀ j, j ∈ G.roots → v i j = true → G.run (x i) j = true from
        this G.out (Finset.mem_insert_self _ _) (out i)
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj flag
        apply (G.semantics _ _).mp
        apply (G.tree j).monotone (r := v i) (G.tree_safe j)
          (fun k hk => ih k hk.2 (Finset.mem_insert_of_mem hk.1))
        unfold Expr.eval
        rw [hx i j hj]
        exact (hy j hj).2 i flag
    · rintro i k ne u hu inpt ⟨ai,ak⟩
      have h := G.uses u
      rw [ite_eq_left ⟨hu,inpt⟩] at h
      have z : (∑ j ∈ G.roots, (G.tree j).useAt u) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        apply (G.tree j).apart (x i) (x k) _ u ai ak
        rw [hx i j hj,hx k j hj]
        exact (hy j hj).1 i k ne
      omega

theorem restrictAble (G : Graph) {p j : Nat} {v w : Fin p → Reading}
    (e : ∀ i u, u ∈ G.shared → u < j → v i u = w i u) (a : Fin p → Bool) :
    Profile.Able (G.tree j).erase v a ↔ Profile.Able (G.tree j).erase w a := by
  have same (i) (z : (G.tree j).erase.Input) :
      (G.tree j).erase.holds (v i) z ↔ (G.tree j).erase.holds (w i) z :=
    (G.tree j).holds_iff (G.tree_safe j) (fun u hu => e i u hu.1 hu.2) z
  constructor
  · rintro ⟨x,d,h⟩
    exact ⟨x,d,fun i hi => (same i _).mp (h i hi)⟩
  · rintro ⟨x,d,h⟩
    exact ⟨x,d,fun i hi => (same i _).mpr (h i hi)⟩

end Graph
end DAG

#print axioms DAG.Expr.disj_fill
#print axioms DAG.Expr.holds_iff
#print axioms DAG.Graph.packed_iff
#print axioms DAG.Graph.restrictAble
