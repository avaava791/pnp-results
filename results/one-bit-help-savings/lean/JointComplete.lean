import JointZero
import Tradeoff

namespace Joint
open List HalfFamily Cone Cut Ports Front
variable {V : Type} {n d g h : Nat} {u v : List Nat} {ids : List V}
  {leaf : V → Nat}

theorem no_port (s : Setting ids n d u v leaf) (ne : ids ≠ []) :
    Can ids n (task u v leaf) 0 (fun _ => g) h ↔ 2*d ≤ g := by
  constructor
  · rintro ⟨P,w,_,pr,ok⟩
    have empty : P.out = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero w)
    have c : Can ids n (task u v leaf) 0 (fun _ => g) 0 := by
      refine ⟨⟨[],[],P.localD⟩, Nat.le_refl _, Nat.le_refl _, pr,?_⟩
      intro x hx i hi
      have e := ok x hx i hi
      rw [enc,Bank.encode,empty] at e
      exact e
    obtain ⟨i,hi⟩ := exists_mem_of_ne_nil _ ne
    simpa using base s hi c
  · intro plenty
    have hd := s.hd
    have nu : u ≠ [] := length_pos_iff.mp (by rw [s.hu];omega)
    have nv : v ≠ [] := length_pos_iff.mp (by rw [s.hv];omega)
    have each : ∀ i, ∃ D : Circuit, D.gates.length ≤ g ∧
        ∀ x, eval D x [] = task u v leaf i x := by
      intro i
      obtain ⟨D,l,val⟩ := Aggregate.circuit
        (Aggregate.chunk (p:=[u,v,[leaf i]]) (by simp) (by simp [nu,nv]))
      simp [s.hu,s.hv] at l
      exact ⟨D,by omega,fun x => val x []⟩
    let D (i : V) := Classical.choose (each i)
    have valid (i : V) := Classical.choose_spec (each i)
    exact ⟨⟨[],[],D⟩,Nat.le_refl _,Nat.zero_le _,fun i _ => (valid i).1,fun x _ i _ => (valid i).2 x⟩

/-- All integer budgets, including impossibility, for at least two distinct leaves. -/
theorem all_budgets (s : Setting ids n d u v leaf) (many : DistinctLeaves ids leaf)
    (nd : (ids.map leaf).Nodup) (b g : Nat) :
    costAt ids n (task u v leaf) b (fun _ => g) =
      if g = 0 then (if ids.length ≤ b then some (2*d+ids.length-1) else none)
      else if b = 0 then (if 2*d ≤ g then some 0 else none)
      else some (if b = 1 ∧ g ≤ d then 2*d-1 else 2*d-g) := by
  have ne : ids ≠ [] := by obtain ⟨i,hi,_⟩ := many;exact ne_nil_of_mem hi
  split
  · rename_i z
    subst g
    split
    · rename_i yes
      exact (Front.exact _).mpr (fun h => by simp [JointZero.exact_iff s ne nd,yes])
    · rename_i no
      exact Front.infeasible.mpr (fun ⟨h,c⟩ => no ((JointZero.exact_iff s ne nd _ _).mp c).1)
  · split
    · rename_i z
      subst b
      split
      · rename_i yes
        exact (Front.exact _).mpr (fun h => by simp [no_port s ne,yes])
      · rename_i no
        exact Front.infeasible.mpr (fun ⟨h,c⟩ => no ((no_port s ne).mp c))
    · exact profile s many (by omega) (by omega)

end Joint
