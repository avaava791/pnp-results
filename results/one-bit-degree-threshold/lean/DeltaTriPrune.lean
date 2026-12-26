import DeltaTokens
import DeltaTriCheck

/- Removing a constant wire at any point costs no duplications. Unary
   changes can be absorbed into the next merge or the final polarity. -/
namespace DeltaTriPrune
open DeltaBase List
variable {X Y : Type} {f u v : Signal X} {xs ys : List (Signal X)} {b c : Nat}

def Varies (f : Signal X) := ∃ x y, f x ≠ f y

theorem raise (run : Recipe f b xs) (le : b ≤ c) : Recipe f c xs := by
  induction run generalizing c with
  | terminal use => exact .terminal use
  | merge _ ih => exact .merge (ih le)
  | duplicate _ ih =>
    cases c with
    | zero => omega
    | succ c => exact .duplicate (ih (by omega))
  | perm p _ ih => exact .perm p (ih le)

theorem extra (run : Recipe f b xs) (v : Signal X) : Recipe f b (v::xs) := by
  have ne : xs ≠ [] := by
    induction run with
    | terminal | merge | duplicate => simp
    | perm p _ ih => exact fun e => ih (List.length_eq_zero_iff.mp (by rw [←p.length_eq,e];rfl))
  match xs with
  | [] => contradiction
  | x::xs => exact .merge (g:=fun _ t => t) run

theorem pull (run : Recipe f b xs) (r : Y → X) :
    Recipe (f ∘ r) b (xs.map (fun a => a ∘ r)) := by
  induction run with
  | terminal use =>
    apply Recipe.terminal
    intro x y agree
    exact use _ _ (fun a ha => agree (a ∘ r) (mem_map_of_mem (f:=fun g => g ∘ r) ha))
  | @merge b g u v rest _ ih => exact .merge (g:=g) ih
  | duplicate _ ih => exact .duplicate ih
  | perm p _ ih => exact .perm (p.map _) ih

private abbrev Item (X : Type) := Signal X × Option (Signal X)
private def Good (t : Item X) : Prop :=
  match t.2 with
  | none => ∃ c, t.1 = fun _ => c
  | some w => ∃ k : Bool → Bool, t.1 = fun x => k (w x)

private theorem prune (run : Recipe f b xs) (var : Varies f)
    {ts : List (Item X)} (eq : ts.map Prod.fst = xs) (good : ∀ a ∈ ts, Good a) :
    Recipe f b (ts.filterMap Prod.snd) := by
  induction run generalizing ts with
  | terminal h =>
    obtain ⟨⟨v,r⟩,rfl,e⟩ := map_eq_singleton_iff.mp eq
    have gv := good _ mem_cons_self
    dsimp only at e
    subst v
    cases r with
    | none =>
      obtain ⟨t,et⟩ := gv
      obtain ⟨x,y,ne⟩ := var
      apply False.elim
      apply ne
      apply h
      intro a ha
      rw [mem_singleton.mp ha]
      dsimp only at et
      rw [et]
    | some w =>
      obtain ⟨k,ek⟩ := gv
      apply Recipe.terminal
      intro x y agree
      apply h x y
      intro g hg
      rw [mem_singleton.mp hg]
      dsimp only at ek
      rw [ek]; exact congrArg k (agree w mem_cons_self)
  | @merge b op u v rest _ ih =>
    obtain ⟨⟨s,p⟩,us,rfl,h1,e⟩ := map_eq_cons_iff.mp eq
    obtain ⟨⟨t,q⟩,ws,rfl,h2,ew⟩ := map_eq_cons_iff.mp e
    dsimp only at h1 h2
    subst s; subst t
    have l := good _ mem_cons_self
    have r := good _ (mem_cons_of_mem _ mem_cons_self)
    have rec' (z : Option (Signal X)) (g : Good (join op u v,z)) :
        Recipe f b (((join op u v,z)::ws).filterMap Prod.snd) := by
      apply ih (by rw [map_cons,ew])
      intro a ha
      rcases mem_cons.mp ha with rfl|ha
      · exact g
      · exact good _ (mem_cons_of_mem _ (mem_cons_of_mem _ ha))
    cases p <;> cases q
    · obtain ⟨a,h⟩ := l; obtain ⟨c,k⟩ := r
      exact rec' none ⟨op a c,by dsimp only at h k;rw [h,k];rfl⟩
    · rename_i w
      obtain ⟨a,h⟩ := l; obtain ⟨c,k⟩ := r
      exact rec' (some w) ⟨fun y => op a (c y),by dsimp only at h k;rw [h,k];rfl⟩
    · rename_i w
      obtain ⟨a,h⟩ := l; obtain ⟨c,k⟩ := r
      exact rec' (some w) ⟨fun y => op (a y) c,by dsimp only at h k;rw [h,k];rfl⟩
    · rename_i w z
      obtain ⟨a,h⟩ := l; obtain ⟨c,k⟩ := r
      let combine := fun x y => op (a x) (c y)
      exact .merge (g:=combine) (rec' (some (join combine w z))
        ⟨id,by dsimp only at h k;rw [h,k];rfl⟩)
  | @duplicate b u rest _ ih =>
    obtain ⟨⟨a,p⟩,us,rfl,h,e⟩ := map_eq_cons_iff.mp eq
    dsimp only at h
    subst a
    have step := ih (ts:=(u,p)::(u,p)::us) (by rw [map_cons,map_cons,e])
      (fun t ht => good t (by simpa using ht))
    cases p with
    | none => exact raise step (by omega)
    | some v => exact .duplicate step
  | perm p _ ih =>
    obtain ⟨us,e,q⟩ := DeltaTokens.lift_perm p eq
    exact .perm (q.filterMap _) (ih e (fun a ha => good _ (q.mem_iff.mpr ha)))

theorem drop_const (var : Varies f) (t : Bool)
    (run : Recipe f b ((fun _ => t)::xs)) : Recipe f b xs := by
  let keep (u : Signal X) : Item X := (u,some u)
  let ts : List (Item X) := ((fun _ => t),none)::xs.map keep
  have good (a : Item X) (h : a ∈ ts) : Good a := by
    rcases mem_cons.mp h with rfl|h
    · exact ⟨t,rfl⟩
    obtain ⟨u,_,rfl⟩ := mem_map.mp h
    exact ⟨id,rfl⟩
  have e : ts.map Prod.fst = (fun _ => t)::xs := by simp [ts,keep,Function.comp_def]
  have k : ts.filterMap Prod.snd = xs := by
    suffices (xs.map keep).filterMap Prod.snd = xs from this
    clear run e good ts
    induction xs with
    | nil => rfl
    | cons u xs ih => exact congrArg (u :: ·) ih
  rw [← k]
  exact prune run var e good

theorem clean_start {r : Nat → Signal X} {m : Nat} (var : Varies f)
    (allow : ∀ g ∈ ys, Allowed r m g)
    (run : Recipe f b ((range m).map r ++ ys)) :
    Recipe f (b+ys.length) ((range m).map r) := by
  induction ys generalizing b with
  | nil => simpa using run
  | cons v ys ih =>
    have rest : ∀ g ∈ ys, Allowed r m g := fun g h => allow _ (mem_cons_of_mem _ h)
    have r1 := Recipe.perm perm_middle.symm run
    rcases allow v mem_cons_self with ⟨i,hi,rfl⟩|⟨t,rfl⟩
    · have a : r i ∈ (range m).map r ++ ys := mem_append_left _ (mem_map_of_mem (mem_range.mpr hi))
      classical
      have pm := perm_cons_erase a
      have z := Recipe.perm pm (Recipe.duplicate (Recipe.perm (pm.symm.cons _) r1))
      exact raise (ih rest z) (by rw [length_cons];omega)
    · exact raise (ih rest (drop_const var t r1)) (by rw [length_cons];omega)

end DeltaTriPrune
