import TripleMix
import SmallMixed
import TripleTouch

/- If two unread inputs have a mixed derivative identically one, the
   decoder must be injective in its auxiliary bit on each of their
   squares. The first difference along either input is then transmitted
   unchanged, including at every setting of the remaining coordinates. -/
namespace TripleCross
open List HalfFamily Cone SmallFace TripleMix TripleTouch
variable {n i j k : Nat} {A B C : List Nat} {f : Bits → Bool} {D E : Circuit}

def bit (E : Circuit) (x : Bits) := eval E x []

theorem difference (ok : Rows.Realizes n f D E)
    (ni : ¬Touch n D i) (nj : ¬Touch n D j) (m : Mixed n f i j)
    {x : Bits} (hx : x ∈ cube n) :
    (f x ^^ f (flip x i)) = (bit E x ^^ bit E (flip x i)) := by
  have h := m x hx
  have at_i := Rows.flip_mem hx i
  have at_j := Rows.flip_mem hx j
  have at_ji := Rows.flip_mem at_j i
  unfold Edge at h
  rw [← ok x hx,← ok _ at_i,← ok _ at_j,← ok _ at_ji,
      off ni hx,off nj hx,off ni at_j,off nj hx] at h
  rw [← ok x hx,← ok _ at_i,off ni hx]
  exact (SmallMixed.preserves (fun b => eval D x [b]) _ _ _ _ h).2

theorem transfer (ok : Rows.Realizes n f D E)
    (ni : ¬Touch n D i) (nj : ¬Touch n D j) (m : Mixed n f i j)
    (w : Mixed n f i k) : Mixed n (bit E) i k := by
  intro x hx
  unfold Edge
  rw [← difference ok ni nj m hx,← difference ok ni nj m (Rows.flip_mem hx k)]
  exact w _ hx

theorem needed (s : Shape n f A B C) (ok : Rows.Realizes n f D E)
    (hi : i ∈ A) (hj : j ∈ B) (ni : ¬Touch n D i) (nj : ¬Touch n D j) :
    A.length+B.length+C.length ≤ E.gates.length := by
  have ab := s.ab _ hi _ hj
  have first (x) (h : Mixed n f i x) : Mixed n (bit E) i x :=
    transfer ok ni nj ab h
  have second (x) (h : Mixed n f j x) : Mixed n (bit E) j x :=
    transfer ok nj ni (TripleMix.symm ab) h
  have live : ∀ a ∈ A ++ B ++ C, ∃ x ∈ cube n, bit E (flip x a) ≠ bit E x := by
    intro a ha
    simp only [mem_append] at ha
    rcases ha with (h|h)|h
    · exact essential (TripleMix.symm (second a (TripleMix.symm (s.ab _ h _ hj))))
    · exact essential (TripleMix.symm (first a (s.ab _ hi _ h)))
    · exact essential (TripleMix.symm (second a (s.bc _ hj _ h)))
  obtain ⟨c,hc⟩ := exists_mem_of_ne_nil C s.c
  have tri : Triangle n (bit E) (A ++ B ++ C) :=
    ⟨i,by simp [hi],j,by simp [hj],c,by simp [hc],first _ ab,
      first _ (TripleMix.symm (s.ca _ hc _ hi)),second _ (s.bc _ hj _ hc)⟩
  simpa only [length_append] using
    SmallMixed.obstruction (E:=E) s.nd live tri (fun _ _ => rfl)

theorem either (s : Shape n f A B C) (ok : Rows.Realizes n f D E)
    (cheap : E.gates.length < A.length+B.length+C.length) :
    All n D A ∨ All n D B := by
  by_cases a : All n D A
  · exact .inl a
  right
  intro j hj
  apply Classical.byContradiction
  intro nj
  apply a
  intro i hi
  exact Classical.byContradiction (fun ni => Nat.not_le.mpr cheap (needed s ok hi hj ni nj))

theorem two (s : TripleMix.Shape n f A B C) (ok : Rows.Realizes n f D E)
    (cheap : E.gates.length < A.length+B.length+C.length) :
    (All n D A ∧ All n D B) ∨ (All n D B ∧ All n D C) ∨ (All n D C ∧ All n D A) := by
  rcases either s ok cheap with a|b
  · rcases either s.cycle ok (by omega) with b|c
    · exact .inl ⟨a,b⟩
    · exact .inr (.inr ⟨c,a⟩)
  · rcases either s.cycle.cycle ok (by omega) with c|a
    · exact .inr (.inl ⟨b,c⟩)
    · exact .inl ⟨a,b⟩

end TripleCross
