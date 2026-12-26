import Cone

/- A circuit on m essential signals using at most m binary gates
   amounts to a tree computation with at most one duplication.
   The duplication may occur at any intermediate signal. -/
namespace DeltaBase
open Cone List

abbrev Signal (α : Type) := α → Bool
abbrev Op := Bool → Bool → Bool
variable {α : Type} {F u v : Signal α} {b : Nat} {fs : List (Signal α)}

def join (g : Op) (u v : Signal α) : Signal α := fun x => g (u x) (v x)

def Based (F : Signal α) (fs : List (Signal α)) : Prop :=
  ∀ x y, (∀ f ∈ fs, f x = f y) → F x = F y

/-- A sequence of binary merges using at most b duplications. -/
inductive Recipe (F : Signal α) : Nat → List (Signal α) → Prop
| terminal {b : Nat} {u : Signal α} : Based F [u] → Recipe F b [u]
| merge {b : Nat} {g : Op} {u v : Signal α} {rest : List (Signal α)} :
    Recipe F b (join g u v :: rest) → Recipe F b (u :: v :: rest)
| duplicate {b : Nat} {u : Signal α} {rest : List (Signal α)} :
    Recipe F b (u :: u :: rest) → Recipe F (b+1) (u :: rest)
| perm {b : Nat} {xs ys : List (Signal α)} :
    xs.Perm ys → Recipe F b ys → Recipe F b xs

theorem Recipe.based (h : Recipe F b fs) : Based F fs := by
  induction h with
  | terminal H => exact H
  | @merge b g u v rest _ ih =>
    intro x y agree
    apply ih x y
    intro f hf
    rcases mem_cons.mp hf with rfl|h
    · unfold join; exact congr (congrArg g (agree u mem_cons_self)) (agree v (by simp))
    · exact agree _ (mem_cons_of_mem _ (mem_cons_of_mem _ h))
  | duplicate _ ih =>
    intro x y agree
    apply ih x y
    intro f hf
    exact agree _ (by simpa using hf)
  | perm p _ ih =>
    intro x y agree
    exact ih x y (fun f hf => agree f (p.mem_iff.mpr hf))

theorem Recipe.copies {k : Nat} (h : Recipe F b (replicate (k+1) u ++ fs)) :
    Recipe F (b+k) (u :: fs) := by
  induction k generalizing b with
  | zero => simpa using h
  | succ k ih =>
    rw [replicate_succ,cons_append,replicate_succ,cons_append] at h
    have hh := Recipe.duplicate h
    rw [← cons_append, ← replicate_succ] at hh
    rw [show b+k.succ=b+1+k by omega]
    exact ih hh

private def wire (inputs : α → List Bool) (gs : List Gate) (w : Wire) : Signal α :=
  fun x => read (inputs x) [] (run (inputs x) [] gs) w

private theorem unroll (inputs : α → List Bool) (gs : List Gate) (ws : List Wire)
    (use : Recipe F b (ws.map (wire inputs gs))) :
    ∃ (c : Nat) (xs : List Wire), c + xs.length ≤ b + ws.length + gs.length ∧
      Recipe F c (xs.map (wire inputs [])) := by
  induction gs generalizing b ws with
  | nil => exact ⟨b,ws,by simp,use⟩
  | cons g gs ih =>
    let live := ws.filter (fun w => decide (w = .gate 0))
    let tail := ws.filter (fun w => !decide (w = .gate 0))
    have pe : (live ++ tail).Perm ws := filter_append_perm _ _
    have len := pe.length_eq
    rw [length_append] at len
    have recover : tail.map (wire inputs (g :: gs)) =
        (tail.map older).map (wire inputs gs) := by
      rw [map_map]
      apply map_congr_left
      intro w hw
      funext x
      exact read_older _ _ _ _ _ (by simpa using (mem_filter.mp hw).2)
    have copies : live.map (wire inputs (g :: gs)) =
        replicate live.length (join g.op (wire inputs gs g.left) (wire inputs gs g.right)) := by
      apply map_eq_replicate_iff.mpr
      intro w hw
      rw [of_decide_eq_true (mem_filter.mp hw).2]
      rfl
    have r := Recipe.perm (pe.map _) use
    rw [map_append,recover,copies] at r
    cases h : live.length with
    | zero =>
      rw [h,replicate_zero,nil_append] at r
      obtain ⟨c,z,hz,rr⟩ := ih _ r
      rw [length_map] at hz
      exact ⟨c,z,by rw [length_cons];omega,rr⟩
    | succ k =>
      rw [h] at r
      have m := Recipe.merge r.copies
      obtain ⟨c,z,hz,rr⟩ := ih (g.left :: g.right :: tail.map older) m
      simp only [length_cons,length_map] at hz
      exact ⟨c,z,by rw [length_cons];omega,rr⟩

private theorem cover {β : Type} {xs ys : List β} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    ∃ us, ys.Perm (xs ++ us) := by
  classical
  induction xs generalizing ys with
  | nil => exact ⟨ys, Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := nodup_cons.mp nd
    obtain ⟨yes,sub⟩ := cons_subset.mp sub
    obtain ⟨us,pe⟩ := ih (ys := ys.erase x) nd (by
      intro y hy
      exact (mem_erase_of_ne (by intro h; subst y; contradiction : y ≠ x)).mpr (sub hy))
    exact ⟨us,(perm_cons_erase yes).trans (pe.cons _)⟩

def Needs (F : Signal α) (raw : Nat → Signal α) (m : Nat) : Prop :=
  ∀ i < m, ∃ x y, (∀ j < m, j ≠ i → raw j x = raw j y) ∧ F x ≠ F y

def Allowed (raw : Nat → Signal α) (m : Nat) (f : Signal α) : Prop :=
  (∃ i < m, f = raw i) ∨ (∃ c : Bool, f = fun _ => c)

theorem start (C : Circuit) (inputs : α → List Bool) (raw : Nat → Signal α) (m : Nat)
    (ok : ∀ i : Nat, Allowed raw m (fun x => (inputs x)[i]?.getD false))
    (eq : ∀ x, F x = eval C (inputs x) [])
    (need : Needs F raw m) :
    ∃ (b : Nat) (extra : List (Signal α)),
      b + m + extra.length ≤ C.gates.length + 1 ∧
      (∀ f ∈ extra, Allowed raw m f) ∧
      Recipe F b ((List.range m).map raw ++ extra) := by
  have h : Recipe F 0 ([C.out].map (wire inputs C.gates)) := by
    apply Recipe.terminal
    intro x y agree
    rw [eq,eq]
    exact agree _ mem_cons_self
  obtain ⟨b,ws,bound,use⟩ := unroll inputs _ _ h
  let xs := ws.map (wire inputs [])
  have ok' : ∀ f ∈ xs, Allowed raw m f := by
    intro f hf
    obtain ⟨w,_,rfl⟩ := mem_map.mp hf
    cases w with
    | input i => exact ok i
    | fixed c => exact .inr ⟨c,rfl⟩
    | _ => exact .inr ⟨false, rfl⟩
  have sub : (range m).map raw ⊆ xs := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hf
    obtain ⟨x,y,same,ne⟩ := need i (mem_range.mp hi)
    apply Classical.byContradiction
    intro absent
    apply ne
    apply use.based
    intro g hg
    rcases ok' g hg with ⟨j,hj,rfl⟩|⟨c,rfl⟩
    · exact same j hj (by intro e; subst j; contradiction)
    · rfl
  have nd : ((range m).map raw).Nodup := by
    apply pairwise_map.mpr
    apply pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [getElem_range,getElem_range]
    rw [length_range] at hi hj
    obtain ⟨x,y,same,ne⟩ := need i hi
    intro e
    apply ne
    apply use.based x y
    intro g hg
    rcases ok' g hg with ⟨k,hk,rfl⟩|⟨c,rfl⟩
    · by_cases hki : k = i
      · rw [hki,e]; exact same j hj (by omega)
      · exact same k hk hki
    · rfl
  obtain ⟨extra,p⟩ := cover nd sub
  refine ⟨b,extra,?_,fun f hf => ok' f (p.mem_iff.mpr (mem_append_right _ hf)),
    Recipe.perm p.symm use⟩
  have l := p.length_eq
  simp only [xs,length_map,length_append,length_range] at l
  simp only [length_cons,length_nil] at bound
  omega

end DeltaBase
