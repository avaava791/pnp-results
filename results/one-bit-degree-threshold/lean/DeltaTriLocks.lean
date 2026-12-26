import DeltaTriFace
namespace DeltaTriTight
open List DeltaBase DeltaTriPrune
open DeltaTri (insertAt put clip)

variable {N j b m : Nat} {d : Vec} {f : Wire}

private theorem pinned (hj : 2*j+2 ≤ N) :
    ((start N).map (fun u => u ∘ pin j d)).Perm
      ((fun _ => d (2*j))::(fun _ => d (2*j+1))::start (N-2)) := by
  let R := N-(2*j+2)
  let U (l : Nat) := raw l ∘ pin j d
  have a : (range (2*j)).map U = (range (2*j)).map raw := by
    apply map_congr_left
    intro l hl
    have lt := mem_range.mp hl
    funext z
    simp [U,Function.comp_def,pin,raw,insertAt,put,clip,lt,Nat.not_le_of_lt lt]
  have c : (range R).map (U ∘ fun l => 2*j+2+l) =
      (range R).map (raw ∘ fun l => 2*j+l) := by
    apply map_congr_left
    intro l _
    funext z
    have one : ¬ (2*j+2+l ≤ 2*j+1) := by omega
    have two : ¬ (2*j+2+l < 2*j) := by omega
    simp [U,Function.comp_def,pin,raw,insertAt,put,clip,one,two,
      show 2*j+2+l-2=2*j+l by omega]
  have e : U (2*j) = fun _ => d (2*j) := by
    funext z; simp [U,Function.comp_def,pin,raw,insertAt,put]
  have e' : U (2*j+1) = fun _ => d (2*j+1) := by
    funext z; simp [U,Function.comp_def,pin,raw,insertAt,put]
  change (h::k::((range N).map raw).map (fun u => u ∘ pin j d)).Perm _
  rw [map_map]
  change (h::k::(range N).map U).Perm (_::_::h::k::(range (N-2)).map raw)
  rw [show N-2=2*j+R by unfold R;omega,range_add (n:=2*j) (m:=R),map_append,map_map,
    show N=2*j+2+R by unfold R;omega,range_add (n:=2*j+2),map_append,map_map,c,
    range_succ,range_succ,map_append,map_append,a,map_singleton,map_singleton,e,e']
  simp only [append_assoc,cons_append,nil_append]
  let pre := h::k::(range (2*j)).map raw
  exact (perm_middle (l₁:=pre)).trans ((perm_middle (l₁:=pre)).cons _)

theorem pin_start (hj : 2*j+2 ≤ N) (var : Varies (f ∘ pin j d))
    (run : Recipe f b (start N)) : Recipe (f ∘ pin j d) b (start (N-2)) :=
  drop_const var (d (2*j+1)) (drop_const var (d (2*j))
    (.perm (pinned hj).symm (pull run _)))

private theorem noMissing (both : BothHidden (f ∘ pin j d)) (u : Wire) (rest : List Tag)
    (p : (input N).Perm (.inr u :: rest)) : ¬ Can (pin j d) f b rest := by
  have mem : Sum.inr u ∈ input N := p.mem_iff.mpr mem_cons_self
  have ok : u ∈ known (input N) := mem_filterMap.mpr ⟨_,mem,rfl⟩
  rw [input_known] at ok
  simp only [mem_cons,not_mem_nil,or_false] at ok
  have agree (s t u v : Bool) (w : Wire)
      (hw : w ∈ ((range N).map (Sum.inl : Nat → Tag)).map (readOn (pin j d))) (x : Vec) :
      w (x,s,t) = w (x,u,v) := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    rfl
  intro run
  rcases ok with rfl|rfl
  · obtain ⟨x,t,e⟩ := both.1
    apply e
    apply run.based
    intro w hw
    have z := (p.cons_inv.map (readOn (pin j d))).mem_iff.mpr hw
    exact (mem_cons.mp z).elim (fun eq => by rw [eq];rfl) (fun m => agree _ _ _ _ w m x)
  · obtain ⟨x,s,e⟩ := both.2
    apply e
    apply run.based
    intro w hw
    have z := (((Perm.swap _ _ _).trans p).cons_inv.map (readOn (pin j d))).mem_iff.mpr hw
    exact (mem_cons.mp z).elim (fun eq => by rw [eq];rfl) (fun m => agree _ _ _ _ w m x)

theorem locked (hj : 2*j+2 ≤ N) (both : BothHidden (f ∘ pin j d))
    (lb : ∀ c, Recipe (f ∘ pin j d) c (start (N-2)) → b ≤ c) :
    Tight (pin j d) f b (input N) := by
  refine ⟨?_,noMissing both⟩
  intro c lt z
  have a := Recipe.perm (pinned (d:=d) hj).symm (F:=f ∘ pin j d) (b:=c)
  rw [← read_input,map_map] at a
  have var := both.hidden.varies
  exact Nat.not_le_of_gt lt (lb _ (drop_const var _ (drop_const var _ (a z))))

theorem fix_raw {i : Nat} (lo : 2*j ≤ i) (hi : i ≤ 2*j+1) :
    raw i ∘ pin j d = fun _ => d i := by
  funext z
  simp [raw,pin,insertAt,put,lo,hi]

end DeltaTriTight
