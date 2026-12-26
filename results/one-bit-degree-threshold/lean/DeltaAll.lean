import DeltaPanel
import DeltaCases

/- Reduction of the exact pair bound to two near-tree exclusions.
   Only the unshifted target is needed in both of them. -/
namespace DeltaAll
open Cone DeltaSpec DeltaCore DeltaForm DeltaFloor DeltaFinite DeltaCases

def Eight : Prop :=
  ∀ (C : Circuit) (i : Nat), (i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8) →
    (∀ x y : Vec, x i = false → y i = false →
      (∀ a < 9, a ≠ 3 → a ≠ 6 → x a = y a) →
      value C 9 x = value C 9 y → target 3 x = target 3 y) →
    9 ≤ C.gates.length

private theorem singleton (base : Eight) (C : Circuit) (i : Nat)
    (ok : Omits C 1) (hi : coeff 1 i) (use : ctrl C i false) : 11 ≤ C.gates.length := by
  let O : Vec := fun _ => false
  let u : Vec := fun j => decide (j = i)
  let p := DeltaFix.insert [i] O id
  let q := DeltaFix.insert [i] (DeltaFix.toggle O i) id
  have pos : i < 9 := by unfold coeff at hi;omega
  have pinned (x : Vec) (hx : x i = false) : p x = x := by
    funext j
    by_cases e : j = i
    · subst j; simp [p,DeltaFix.insert,O,hx]
    · simp [p,DeltaFix.insert,e]
  have non : ∃ x y : Vec, value C 9 (p x) ≠ value C 9 (p y) := by
    apply Classical.byContradiction
    intro no
    let d : Vec := fun j => decide (j = 3)
    have ui : d i = false := by
      have ne : i ≠ 3 := by unfold coeff at hi;omega
      simp [d,ne]
    have bad := DeltaPinned.rigid C 1 i (by decide) ok hi d ui false (by
      intro z hz
      let a := fun j => z j ^^ d j
      have ha : a i = false := by simp [a,hz,ui]
      have eq : value C 9 (p a) = value C 9 (p z) :=
        Classical.byContradiction fun ne => no ⟨a,z,ne⟩
      rw [pinned a ha,pinned z hz] at eq
      rw [Bool.xor_false]
      exact eq) 3 (by decide)
    simp [d] at bad
  have changed : ∃ x : Vec, value C 9 (p x) ≠ value C 9 (q x) := by
    apply Classical.byContradiction
    intro no
    have shift (x : Vec) : value C 9 (fun j => x j ^^ u j) = value C 9 x := by
      have eq : value C 9 (p x) = value C 9 (q x) :=
        Classical.byContradiction fun ne => no ⟨x,ne⟩
      cases h : x i with
      | false =>
        have flip : (fun j => x j ^^ u j) = q x := by
          funext j;by_cases e : j=i
          · subst j;simp [q,u,O,DeltaFix.insert,DeltaFix.toggle,h]
          · simp [q,u,DeltaFix.insert,e]
        rw [flip,← eq,pinned x h]
      | true =>
        have flip : (fun j => x j ^^ u j) = p x := by
          funext j;by_cases e : j=i
          · subst j;simp [p,u,O,DeltaFix.insert,h]
          · simp [p,u,DeltaFix.insert,e]
        have same : q x = x := by
          funext j;by_cases e : j=i
          · subst j;simp [q,O,DeltaFix.insert,DeltaFix.toggle,h]
          · simp [q,DeltaFix.insert,e]
        rw [flip,eq,same]
    have su : value C 9 u = value C 9 O := by simpa [O] using shift O
    have bad := DeltaInduct.rigid C 1 (by decide) ok O u (by
      intro z
      change value C 9 _ = (value C 9 z ^^ (value C 9 O ^^ value C 9 u))
      rw [su,Bool.xor_self,Bool.xor_false]
      simpa only [O,Bool.false_xor] using shift z) i pos
    simp [O,u] at bad
  obtain ⟨K,le,b,v⟩ := DeltaFix.save C 9 9 [i] O id (by simp)
    (fun j h => (List.mem_singleton.mp h).symm ▸ pos) (fun _ h _ => h)
    non (fun j h => (List.mem_singleton.mp h).symm ▸ changed) 1
    (Or.inl ⟨rfl,i,by simp,use⟩)
  have k := base K i hi (by
    intro x y hx hy agree same
    rw [v,v,Bool.xor_left_inj] at same
    change value C 9 (p x) = value C 9 (p y) at same
    rw [pinned x hx,pinned y hy] at same
    exact ok x y agree same)
  simp only [List.length_cons,List.length_nil] at le
  omega

private theorem cheapest (C : Circuit) (t : Nat) (ok : Omits C t) :
    ∃ D, Omits D t ∧ D.gates.length ≤ C.gates.length ∧ DeltaCharge.Minimal D := by
  suffices ∀ n : Nat, ∀ E : Circuit, Omits E t → E.gates.length = n →
      ∃ D, Omits D t ∧ D.gates.length ≤ n ∧ DeltaCharge.Minimal D from this _ C ok rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E h len
    by_cases b : DeltaCharge.Minimal E
    · exact ⟨E,h,by omega,b⟩
    apply Classical.byContradiction
    intro fail
    apply b
    intro K v
    apply Nat.le_of_not_lt
    intro small
    have ko : Omits K t := by
      intro x y a eq
      unfold value at eq
      rw [v,v] at eq
      exact h _ _ a eq
    obtain ⟨D,l,r,c⟩ := ih K.gates.length (by omega) K ko rfl
    exact fail ⟨D,l,by omega,c⟩

theorem successor (eight : Eight) (t : Nat) (prev : Exact t) : Exact (t+1) := by
  intro E h
  obtain ⟨C,ok,le,min⟩ := cheapest E _ h
  apply Nat.le_trans _ le
  by_cases used : ∃ g ∈ C.gates, nl g = true ∧ ∃ i < 3*(t+1),
      g.left = .input i ∨ g.right = .input i
  · obtain ⟨g,hg,gn,i,hi,inp⟩ := used
    let j := i/3
    have hj : j < t+1 := by unfold j;omega
    obtain ⟨K,x,b,bound,one,two,val⟩ := DeltaErase.erase_neutral C (3*(t+1+2)) (3*j) (by omega)
      ⟨g,hg,gn,i,by unfold j;omega,by unfold j;omega,inp⟩
      (DeltaSlice.sep ok hj) (DeltaSlice.non ok hj)
    obtain ⟨D,hd,l⟩ := DeltaInduct.restrict C K t j hj ok x b one two val
    have a := prev D hd
    omega
  have avoid : ∀ g ∈ C.gates, nl g = true → ∀ i < 3*(t+1),
      g.left ≠ .input i ∧ g.right ≠ .input i := by
    intro g hg h i l
    exact ⟨fun e => used ⟨g,hg,h,i,l,Or.inl e⟩,fun e => used ⟨g,hg,h,i,l,Or.inr e⟩⟩
  rcases DeltaCases.split C (t+1) (by omega) ok avoid with e|⟨e,i,hi,u⟩|⟨a,b,c,d,inv,i,j,hi,hj,ne,u,v⟩
  · exact e
  · have eq : t = 0 := by omega
    subst t
    exact singleton eight C i ok hi u
  · exact DeltaPanel.lower (by omega) ok min inv hi hj ne u v

theorem exact_all (six : Exact 0) (eight : Eight) (t : Nat) : Exact t := by
  induction t with
  | zero => exact six
  | succ n ih => exact successor eight n ih

theorem shifted (six : Exact 0) (eight : Eight) (H : Nat) :
    (H-MaxAffine.rate H+2)^2 < 12*(H+1) :=
  DeltaInduct.shifted_from_eight (exact_all six eight 6) H

end DeltaAll
