import LiftMap

/- A decoder cheaper than the target needs its incoming bit. Its
   remaining live raw inputs therefore define a mask of size at most
   its gate count. Robustness on that mask defeats the decoder. -/
namespace LiftDecoder
open List HalfFamily Cone TailMin TailTable Ports LiftMap

theorem mask {n : Nat} {f : Bits → Bool} {D E : Circuit}
    (ok : Rows.Realizes n f D E) (sm : D.gates.length < solo n f) :
    ∃ V : Nat → Bool, ((range n).filter V).length ≤ D.gates.length ∧
      ∀ x ∈ cube n, ∀ y ∈ cube n, Same n V x y → ∀ b : Bool, eval D x [b] = eval D y [b] := by
  obtain ⟨s,_,le,agree⟩ := Cone.support (change expose D)
  rw [length_eq] at le
  have port : 0 ∈ s := by
    obtain ⟨x,_,ne⟩ := TriplePort.port ok sm
    apply Classical.byContradiction
    intro absent
    apply ne
    rw [← expose_ok,← expose_ok]
    apply agree
    intro i hi
    cases i with
    | zero => contradiction
    | succ => rfl
  let V := fun i : Nat => decide (i+1 ∈ s)
  let S := (range n).filter V
  refine ⟨V,?_,?_⟩
  · have nd : S.Nodup := nodup_range.filter V
    have sub : TriplePort.more S ⊆ s := by
      intro i hi
      rcases mem_cons.mp hi with rfl|h
      · exact port
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact of_decide_eq_true (mem_filter.mp hj).2
    have l := (TriplePort.more_nd nd).length_le_of_subset sub
    simp only [TriplePort.more,length_cons,length_map] at l
    exact Nat.le_of_succ_le_succ (Nat.le_trans l le)
  · intro x hx y hy same b
    rw [← expose_ok,← expose_ok]
    apply agree
    intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      rw [getElem?_cons_succ,getElem?_cons_succ]
      by_cases lt : j < n
      · rw [same j lt (decide_eq_true hi)]
      · have lx : x.length ≤ j := by rw [(cube_mem _ _).mp hx];omega
        have ly : y.length ≤ j := by rw [(cube_mem _ _).mp hy];omega
        rw [getElem?_eq_none lx,getElem?_eq_none ly]

theorem lower {n H B : Nat} {f : Bits → Bool} (pos : 0 < B) (pay : B ≤ H)
    (upper : solo n f ≤ H)
    (rb : ∀ V : Nat → Bool, ((range n).filter V).length < B → Robust n H f V) :
    solo n f = H ∧ ∀ a t, a < H → One n f t a → B ≤ t := by
  have sz : solo n f = H := by
    obtain ⟨E,c,v⟩ := solo_optimal n f
    apply Nat.le_antisymm upper
    apply Nat.le_of_not_lt
    intro smaller
    have none : (range n).filter (fun _ => false) = [] := by
      apply eq_nil_iff_forall_not_mem.mpr
      intro j h
      exact Bool.false_ne_true (mem_filter.mp h).2
    obtain ⟨x,hx,y,hy,_,e,ne⟩ :=
      (rb (fun _ => false) (by rw [none];exact pos)).1 E (by omega)
    exact ne ((v x hx).symm.trans (e.trans (v y hy)))
  refine ⟨sz,?_⟩
  rintro a t ha ⟨E,D,c,d,ok⟩
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨V,cost,stable⟩ := mask (n:=n) (D:=D) (E:=E) (f:=f) ok (by omega)
  obtain ⟨x,hx,y,hy,same,e,ne⟩ := (rb V (by omega)).1 E (by omega)
  apply ne
  rw [← ok _ hx,← ok _ hy,e,stable x hx y hy same]

end LiftDecoder
