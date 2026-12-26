import DeltaQuadSpec

namespace DeltaQuad
open List HalfFamily Cone DeltaBase DeltaRecipe TailMin

private theorem two_equal {α : Type} {xs : List α} (rep : ¬ xs.Nodup) :
    ∃ a rest, xs.Perm (a :: a :: rest) := by
  classical
  induction xs with
  | nil => exact False.elim (rep nodup_nil)
  | cons a xs ih =>
    by_cases h : a ∈ xs
    · exact ⟨a,xs.erase a,(perm_cons_erase h).cons a⟩
    obtain ⟨b,rest,p⟩ := ih (fun nd => rep (nodup_cons.mpr ⟨h,nd⟩))
    exact ⟨b,a::rest,(p.cons a).trans ((Perm.swap _ _ _).trans ((Perm.swap _ _ _).cons b))⟩

/-- All multiplicities of identical leaves are recorded as duplications.
    In particular the sum of the leaf and duplication counts is preserved. -/
private theorem distinct {α : Type} {F : Signal α} {b : Nat} {xs : List (Signal α)}
    (steps : Steps F b xs) :
    ∃ c ys, Steps F c ys ∧ c + ys.length = b + xs.length ∧ ys.Nodup ∧ ys ⊆ xs := by
  by_cases h : xs.Nodup
  · exact ⟨b,xs,steps,rfl,h,Subset.refl _⟩
  obtain ⟨a,rest,p⟩ := two_equal h
  have l := p.length_eq
  simp only [length_cons] at l
  have next : Steps F (b+1) (a::rest) := .duplicate (.perm p.symm steps)
  obtain ⟨c,ys,s,e,nd,sub⟩ := distinct next
  refine ⟨c,ys,s,by rw [length_cons] at e;omega,nd,?_⟩
  intro g hg
  exact p.mem_iff.mpr (mem_cons_of_mem a (sub hg))
termination_by xs.length
decreasing_by rw [p.length_eq]; simp only [length_cons]; omega

theorem init {N H : Nat} {f : Bits → Bool} (sz : solo N f = H) :
    ∃ (F : Bits → Bool) (b : Nat) (fs : List (Bits → Bool)),
      (∀ x ∈ cube N, F x = f x) ∧ Steps F b fs ∧ b + fs.length ≤ H+1 ∧ fs.Nodup ∧
      (∀ g ∈ fs, (∃ i : Nat, g = fun x => x[i]?.getD false) ∨ (∃ c : Bool, g = fun _ => c)) := by
  obtain ⟨C,len,eq⟩ := solo_optimal N f
  obtain ⟨b,xs,cap,raw,steps⟩ := DeltaRecipe.start C id
  obtain ⟨c,ys,s,e,nd,sub⟩ := distinct steps
  exact ⟨_,c,ys,eq,s,by omega,nd,fun g hg => raw g (sub hg)⟩

end DeltaQuad
