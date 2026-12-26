import TripleCross
import TriplePort
import TripleUpper

/- There is a second constraint at the smallest possible tail size:
   the bank must cover the largest block and at least one other block. -/
namespace TripleLower
open List HalfFamily Cone Rows TripleMix TriplePort SmallFace TailMin TripleSpec
open TripleTouch (All Touch)
variable {n i j k d a : Nat} {A B C S : List Nat} {D E : Circuit} {f : Bits → Bool}

theorem all_join (u : All n D A) (v : All n D B) : All n D (A ++ B) := by
  intro i h
  exact (mem_append.mp h).elim (u i) (v i)

theorem hidden (ok : Realizes n f D E) (sm : D.gates.length < solo n f)
    (nd : (S ++ C).Nodup) (read : All n D S) (full : D.gates.length ≤ S.length) :
    ∀ i ∈ C, ¬ Touch n D i := by
  intro i hi w
  have ne : i ∉ S := fun h => (nodup_append.mp nd).2.2 i h i hi rfl
  have v : All n D (i::S) := by
    intro j hj
    rcases mem_cons.mp hj with rfl|h
    · exact w
    · exact read _ h
  have r := limit ok sm (nodup_cons.mpr ⟨ne,(nodup_append.mp nd).1⟩) v
  rw [length_cons] at r
  omega

theorem missing (nd : (S ++ C).Nodup) (live : ∀ i ∈ C, Depends E i)
    (tiny : E.gates.length + 1 < C.length + S.length) :
    ∃ j ∈ S, Absent n E j := by
  apply Classical.byContradiction
  intro none
  have z : ∀ i ∈ S ++ C, Depends E i := by
    intro i hi
    rcases mem_append.mp hi with h|h
    · apply Classical.byContradiction
      intro no
      exact none ⟨i,h,fun x _ => Rows.off no x []⟩
    · exact live i h
  have t := Cone.bound E _ nd z
  rw [length_append] at t
  omega

theorem required (s : Shape n f A B C) (ok : Realizes n f D E)
    (aa : All n D A) (bb : All n D B)
    (full : D.gates.length ≤ A.length+B.length) :
    C.length + min A.length B.length ≤ E.gates.length+1 := by
  have p := length_pos_iff.mpr s.c
  have l := size s
  have sm : D.gates.length < solo n f := by omega
  have read := all_join aa bb
  have no := hidden ok sm s.nd read (by rw [length_append];omega)
  have live : ∀ i ∈ C, Depends E i := by
    intro i hi
    obtain ⟨x,hx,v⟩ := s.live i (mem_append_right _ hi)
    refine ⟨x,[],fun eq => v ?_⟩
    rw [← ok _ (flip_mem hx i),← ok _ hx,TripleTouch.off (no i hi) hx,eq]
  apply Classical.byContradiction
  intro lt
  have nd : (A ++ C).Nodup := perm_append_comm.nodup_iff.mp s.cycle.cycle.left
  obtain ⟨j,hj,mj⟩ := missing (n:=n) nd live (by omega)
  obtain ⟨k,hk,mk⟩ := missing (n:=n) s.cycle.left live (by omega)
  obtain ⟨i,hi⟩ := exists_mem_of_ne_nil C s.c
  have tri := TriplePort.face ok (no _ hi) mj mk (s.ca _ hi _ hj)
    (TripleMix.symm (s.bc _ hk _ hi)) (s.ab _ hj _ hk)
  have b := SmallMixed.face (more_nd s.left) (exposed ok sm read)
    mem_cons_self (show j+1 ∈ more (A++B) by simp [more,hj])
    (show k+1 ∈ more (A++B) by simp [more,hk]) tri
    (E:=TailTable.change TailTable.expose D) (fun _ _ => rfl)
  simp only [more,length_cons,length_map,length_append,TailTable.length_eq] at b
  omega

theorem pair_bound (s : Shape n f A B C) (ok : Realizes n f D E)
    (ab : All n D A ∧ All n D B) :
    A.length+B.length ≤ D.gates.length ∧
      (D.gates.length ≤ A.length+B.length →
        C.length + min A.length B.length ≤ E.gates.length+1) := by
  refine ⟨?_,required s ok ab.1 ab.2⟩
  by_cases sm : D.gates.length < solo n f
  · simpa using limit ok sm s.left (all_join ab.1 ab.2)
  · have l := size s
    omega

theorem lower (s : Shape n f A B C) (ab : A.length ≤ B.length) (bc : B.length ≤ C.length)
    (w : Ports.One n f d a) (cheap : a < A.length+B.length+C.length) :
    A.length+B.length ≤ d ∧ (d = A.length+B.length → C.length+A.length-1 ≤ a) := by
  obtain ⟨E,D,e,t,v⟩ := w
  rcases TripleCross.two s v (by omega) with z|z|z
  · obtain ⟨l,r⟩ := pair_bound s v z
    exact ⟨by omega,fun h => by have u := r (by omega);omega⟩
  · obtain ⟨l,r⟩ := pair_bound s.cycle v z
    exact ⟨by omega,fun h => by have u := r (by omega);omega⟩
  · obtain ⟨l,r⟩ := pair_bound s.cycle.cycle v z
    exact ⟨by omega,fun h => by have u := r (by omega);omega⟩

theorem exact_size (s : Setting n A B C) :
    solo n (q A B C) = A.length+B.length+C.length :=
  Nat.le_antisymm (TripleUpper.solo n s.a s.b s.c) (size (shape s))

end TripleLower
