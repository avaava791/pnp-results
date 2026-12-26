import Savings

/- A scalar encoder u supplies one bit. Private correctness is required
   only at (x,u(x)). All n raw data wires are available at no charge. -/
namespace TailMin
open List HalfFamily Cone Cut

def Can (n : Nat) (u f : Bits → Bool) (k : Nat) :=
  ∃ D : Circuit, D.gates.length ≤ k ∧ ∀ x ∈ cube n, eval D x [u x] = f x

noncomputable def solo (n : Nat) (f : Bits → Bool) :=
  GateMinimum.size [()] n (fun _ => f)

theorem finite (n : Nat) (u f : Bits → Bool) : ∃ k, Can n u f k := by
  obtain ⟨_,r,s,h⟩ := GateMinimum.table n ((cube n).filter f)
    (fun y hy => (cube_mem _ _).mp (mem_filter.mp hy).1)
  obtain ⟨D,_,val⟩ := Aggregate.circuit s
  refine ⟨_,D,Nat.le_refl _,fun x hx => ?_⟩
  rw [val,Bool.eq_iff_iff,h x ((cube_mem _ _).mp hx)]
  simp [hx]

theorem minimum (n : Nat) (u f : Bits → Bool) :
    ∃ g, ∀ k, Can n u f k ↔ g ≤ k := by
  obtain ⟨k,ok⟩ := finite n u f
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ Can n u f j
    · obtain ⟨j,lt,t⟩ := h
      exact ih j lt t
    refine ⟨k,fun j => ⟨fun t => Nat.le_of_not_lt (fun lt => h ⟨j,lt,t⟩),?_⟩⟩
    obtain ⟨D,l,v⟩ := ok
    exact fun e => ⟨D,Nat.le_trans l e,v⟩

noncomputable def fee (n : Nat) (u f : Bits → Bool) : Nat :=
  Classical.choose (minimum n u f)

theorem iff_le {n k : Nat} {u f : Bits → Bool} :
    Can n u f k ↔ fee n u f ≤ k :=
  Classical.choose_spec (minimum n u f) k

theorem optimal (n : Nat) (u f : Bits → Bool) :
    ∃ D : Circuit, D.gates.length = fee n u f ∧ ∀ x ∈ cube n, eval D x [u x] = f x := by
  obtain ⟨D,l,v⟩ := iff_le.mpr (Nat.le_refl (fee n u f))
  exact ⟨D,Nat.le_antisymm l (iff_le.mp ⟨D,Nat.le_refl _,v⟩),v⟩

theorem solo_optimal (n : Nat) (f : Bits → Bool) :
    ∃ E : Circuit, E.gates.length = solo n f ∧ ∀ x ∈ cube n, eval E x [] = f x := by
  obtain ⟨gs,out,l,v⟩ := GateMinimum.optimal [()] n (fun _ => f)
  exact ⟨⟨gs,out ()⟩,l,fun x hx => v x hx () mem_cons_self⟩

theorem solo_le {n : Nat} {f : Bits → Bool} {D : Circuit}
    (ok : ∀ x ∈ cube n, eval D x [] = f x) : solo n f ≤ D.gates.length :=
  GateMinimum.fits_iff.mp ⟨D.gates,fun _ => D.out,Nat.le_refl _,fun x hx _ _ => ok x hx⟩

theorem lower (n : Nat) (u f : Bits → Bool) :
    solo n f ≤ solo n u + fee n u f := by
  obtain ⟨E,le,ve⟩ := solo_optimal n u
  obtain ⟨D,ld,vd⟩ := optimal n u f
  let P : Plan Unit := ⟨E.gates,[E.out],fun _ => D⟩
  obtain ⟨gs,out,l,v⟩ := Inline.compile P [()]
  have ok : ∀ x ∈ cube n, eval (⟨gs,out ()⟩ : Circuit) x [] = f x := by
    intro x hx
    have t := v x () mem_cons_self
    change _ = eval D x [eval E x []] at t
    rw [ve x hx] at t
    exact t.trans (vd x hx)
  have bound := solo_le ok
  simpa [l,cost,P,le,ld] using bound

end TailMin
