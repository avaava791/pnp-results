import DeltaBase

/- Trace every live wire back to the leaves. The final signal is F
   itself, and the duplication count records exactly the copies made
   along the trace. Gates unused by the output need not be charged. -/
namespace DeltaRecipe
open Cone List DeltaBase

variable {α : Type} {F u : Signal α} {b : Nat} {fs : List (Signal α)}

inductive Steps (F : Signal α) : Nat → List (Signal α) → Prop
| terminal : Steps F 0 [F]
| merge {b : Nat} {g : Op} {u v : Signal α} {rest : List (Signal α)} :
    Steps F b (join g u v :: rest) → Steps F b (u :: v :: rest)
| duplicate {b : Nat} {u : Signal α} {rest : List (Signal α)} :
    Steps F b (u :: u :: rest) → Steps F (b+1) (u :: rest)
| perm {b : Nat} {xs ys : List (Signal α)} :
    xs.Perm ys → Steps F b ys → Steps F b xs

theorem Steps.recipe (h : Steps F b fs) : Recipe F b fs := by
  induction h with
  | terminal => exact .terminal (fun _ _ agree => agree _ mem_cons_self)
  | merge _ ih => exact .merge ih
  | duplicate _ ih => exact .duplicate ih
  | perm p _ ih => exact .perm p ih

theorem Steps.based (h : Steps F b fs) : Based F fs := h.recipe.based

theorem Steps.copies {k : Nat} (h : Steps F b (replicate (k+1) u ++ fs)) :
    Steps F (b+k) (u :: fs) := by
  induction k generalizing b with
  | zero => simpa using h
  | succ k ih =>
    rw [replicate_succ,cons_append,replicate_succ,cons_append] at h
    have hh := Steps.duplicate h
    rw [← cons_append, ← replicate_succ] at hh
    rw [show b+k.succ=b+1+k by omega]
    exact ih hh

private def wire (inputs : α → List Bool) (gs : List Gate) (w : Wire) : Signal α :=
  fun x => read (inputs x) [] (run (inputs x) [] gs) w

private theorem unroll (inputs : α → List Bool) (gs : List Gate) (ws : List Wire)
    (use : Steps F b (ws.map (wire inputs gs))) :
    ∃ (c : Nat) (xs : List Wire), c + xs.length ≤ b + ws.length + gs.length ∧
      Steps F c (xs.map (wire inputs [])) := by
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
    have r := Steps.perm (pe.map _) use
    rw [map_append,recover,copies] at r
    cases h : live.length with
    | zero =>
      rw [h,replicate_zero,nil_append] at r
      obtain ⟨c,z,hz,rr⟩ := ih _ r
      rw [length_map] at hz
      exact ⟨c,z,by rw [length_cons];omega,rr⟩
    | succ k =>
      rw [h] at r
      have m := Steps.merge r.copies
      obtain ⟨c,z,hz,rr⟩ := ih (g.left :: g.right :: tail.map older) m
      simp only [length_cons,length_map] at hz
      exact ⟨c,z,by rw [length_cons];omega,rr⟩

theorem start (C : Circuit) (inputs : α → List Bool) :
    ∃ (b : Nat) (xs : List (Signal α)), b + xs.length ≤ C.gates.length + 1 ∧
      (∀ f ∈ xs, (∃ i : Nat, f = fun x => (inputs x)[i]?.getD false) ∨
        (∃ c : Bool, f = fun _ => c)) ∧
      Steps (fun x => eval C (inputs x) []) b xs := by
  have h : Steps (fun x => eval C (inputs x) []) 0 ([C.out].map (wire inputs C.gates)) :=
    Steps.terminal
  obtain ⟨b,ws,bound,use⟩ := unroll inputs _ _ h
  refine ⟨b,ws.map (wire inputs []),?_,?_,use⟩
  · rw [length_map]
    simp only [length_cons,length_nil] at bound
    omega
  · intro f hf
    obtain ⟨w,_,rfl⟩ := mem_map.mp hf
    cases w with
    | input i => exact .inl ⟨i,rfl⟩
    | fixed c => exact .inr ⟨c,rfl⟩
    | _ => exact .inr ⟨false,rfl⟩

theorem inputs {xs : List (Signal α)} {raw : Nat → Signal α} {m : Nat}
    (use : Steps F b xs) (need : Needs F raw m) (ok' : ∀ f ∈ xs, Allowed raw m f) :
    m ≤ xs.length := by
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
  simpa only [length_map,length_range] using nd.length_le_of_subset sub

end DeltaRecipe
