import TripleSpec
import SmallFace

/- The combinatorial hypothesis is odd parity on every square crossing
   two of three blocks. No truth-table representation is required. -/
namespace TripleMix
open HalfFamily List Cone SmallFace Rows TripleSpec
variable {n i j k : Nat} {A B C : List Nat} {f : Bits → Bool}

def Cross (n : Nat) (f : Bits → Bool) (A B : List Nat) :=
  ∀ i ∈ A, ∀ j ∈ B, Mixed n f i j

structure Shape (n : Nat) (f : Bits → Bool) (A B C : List Nat) : Prop where
  nd : (A ++ B ++ C).Nodup
  a : A ≠ []
  b : B ≠ []
  c : C ≠ []
  ab : Cross n f A B
  bc : Cross n f B C
  ca : Cross n f C A

theorem symm (m : Mixed n f i j) : Mixed n f j i :=
  fun _ h => edge_symm (m _ h)

theorem Shape.cycle (s : Shape n f A B C) : Shape n f B C A := by
  have e : (A ++ B ++ C).Perm (B ++ C ++ A) := by
    rw [append_assoc]
    exact perm_append_comm
  exact ⟨e.nodup_iff.mp s.nd,s.b,s.c,s.a,s.bc,s.ca,s.ab⟩

theorem Shape.left (s : Shape n f A B C) : (A ++ B).Nodup :=
  (nodup_append.mp s.nd).1

theorem essential (m : Mixed n f i j) : ∃ x ∈ cube n, f (flip x i) ≠ f x := by
  let x := CenterPlan.base n
  have hx : x ∈ cube n := by simp [x,CenterPlan.base,cube_mem]
  by_cases z : f (flip x i) = f x
  · refine ⟨_,flip_mem hx j,fun e => ?_⟩
    have r := m _ hx
    simp [Edge,z,e] at r
  · exact ⟨x,hx,z⟩

theorem Shape.live (s : Shape n f A B C) :
    ∀ i ∈ A ++ B ++ C, ∃ x ∈ cube n, f (flip x i) ≠ f x := by
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil A s.a
  obtain ⟨b,hb⟩ := exists_mem_of_ne_nil B s.b
  obtain ⟨c,hc⟩ := exists_mem_of_ne_nil C s.c
  intro i hi
  simp only [mem_append] at hi
  rcases hi with (u|u)|u
  · exact essential (s.ab i u b hb)
  · exact essential (s.bc i u c hc)
  · exact essential (s.ca i u a ha)

theorem Shape.tri (s : Shape n f A B C) : Triangle n f (A ++ B ++ C) := by
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil A s.a
  obtain ⟨b,hb⟩ := exists_mem_of_ne_nil B s.b
  obtain ⟨c,hc⟩ := exists_mem_of_ne_nil C s.c
  exact ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],
    s.ab _ ha _ hb,symm (s.ca _ hc _ ha),s.bc _ hb _ hc⟩

theorem shape (s : Setting n A B C) : Shape n (q A B C) A B C := by
  obtain ⟨nd,w,a,b,c⟩ := s
  obtain ⟨d,nc,z⟩ := nodup_append.mp nd
  obtain ⟨na,nb,y⟩ := nodup_append.mp d
  have fa {i : Nat} (hi : i ∈ A) {x : Bits} (hx : x ∈ cube n) :
      Cut.xorOn (flip x i) A = !(Cut.xorOn x A) ∧
      Cut.xorOn (flip x i) B = Cut.xorOn x B ∧ Cut.xorOn (flip x i) C = Cut.xorOn x C :=
    ⟨Cut.toggle x i A hi na (by rw [(cube_mem _ _).mp hx]; exact w i (by simp [hi])),
     Cut.away x i B (fun h => y i hi i h rfl),Cut.away x i C (fun h => z i (by simp [hi]) i h rfl)⟩
  have fb {i : Nat} (hi : i ∈ B) {x : Bits} (hx : x ∈ cube n) :
      Cut.xorOn (flip x i) A = Cut.xorOn x A ∧
      Cut.xorOn (flip x i) B = !(Cut.xorOn x B) ∧ Cut.xorOn (flip x i) C = Cut.xorOn x C :=
    ⟨Cut.away x i A (fun h => y i h i hi rfl),
     Cut.toggle x i B hi nb (by rw [(cube_mem _ _).mp hx]; exact w i (by simp [hi])),
     Cut.away x i C (fun h => z i (by simp [hi]) i h rfl)⟩
  have fc {i : Nat} (hi : i ∈ C) {x : Bits} (hx : x ∈ cube n) :
      Cut.xorOn (flip x i) A = Cut.xorOn x A ∧
      Cut.xorOn (flip x i) B = Cut.xorOn x B ∧ Cut.xorOn (flip x i) C = !(Cut.xorOn x C) :=
    ⟨Cut.away x i A (fun h => z i (by simp [h]) i hi rfl),
     Cut.away x i B (fun h => z i (by simp [h]) i hi rfl),
     Cut.toggle x i C hi nc (by rw [(cube_mem _ _).mp hx]; exact w i (by simp [hi]))⟩
  refine ⟨nd,a,b,c,?_,?_,?_⟩
  · intro i hi j hj x hx
    simp only [Edge,q,fa hi (flip_mem hx j),fa hi hx,fb hj hx]
    cases Cut.xorOn x A <;> cases Cut.xorOn x B <;> cases Cut.xorOn x C <;> decide
  · intro i hi j hj x hx
    simp only [Edge,q,fb hi (flip_mem hx j),fb hi hx,fc hj hx]
    cases Cut.xorOn x A <;> cases Cut.xorOn x B <;> cases Cut.xorOn x C <;> decide
  · intro i hi j hj x hx
    simp only [Edge,q,fc hi (flip_mem hx j),fc hi hx,fa hj hx]
    cases Cut.xorOn x A <;> cases Cut.xorOn x B <;> cases Cut.xorOn x C <;> decide

end TripleMix
