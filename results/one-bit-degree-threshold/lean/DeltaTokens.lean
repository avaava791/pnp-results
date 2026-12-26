import DeltaRecipe
import Rewire
namespace DeltaTokens
open List HalfFamily Cone Aggregate DeltaBase DeltaRecipe Rewire
abbrev Item := (Signal Bits × Nat)
abbrev cost (xs : List Item) := (xs.map Prod.snd).sum
def Can (src : Packet) (gs : List Gate) (u : Item) : Prop :=
  ∀ front : List Gate, ∃ (pre : List Gate) (w : Wire), pre.length = u.2 ∧
    ∀ x : Bits, Cone.read x (src x) (run x (src x) (pre ++ (front ++ gs))) w = u.1 x
def Ready (src : Packet) (gs : List Gate) (xs : List Item) : Prop :=
  ∀ u ∈ xs, Can src gs u
abbrev both (g : DeltaBase.Op) (u v : Item) : Item :=
  (DeltaBase.join g u.1 v.1, u.2+v.2+1)
abbrev reset (u : Item) : Item := (u.1,0)

variable {src : Packet} {gs : List Gate} {u v : Item} {xs : List Item}
  {F : Signal Bits} {b : Nat}

/-- An unshared merge defers both input costs and one binary gate. -/
theorem merge (g : DeltaBase.Op) (ok : Ready src gs (u :: v :: xs)) :
    Ready src gs (both g u v :: xs) := by
  intro t ht
  rcases mem_cons.mp ht with rfl|rest
  · intro front
    obtain ⟨p,w,lp,ep⟩ := ok u mem_cons_self front
    obtain ⟨q,z,lq,eq⟩ := ok v (mem_cons_of_mem _ mem_cons_self) (p ++ front)
    rw [append_assoc] at eq
    let gate : Gate := ⟨g,push q.length w,z⟩
    refine ⟨gate :: (q ++ p),.gate 0,?_,?_⟩
    · simp only [length_cons,length_append,lp,lq,Nat.add_comm v.2 u.2]
    · intro x
      rw [cons_append,append_assoc]
      change g (Cone.read x (src x) (run x (src x) (q ++ (p ++ (front ++ gs))))
        (push q.length w)) (Cone.read x (src x)
        (run x (src x) (q ++ (p ++ (front ++ gs)))) z) = _
      rw [carry,ep,eq]
      rfl
  · exact ok _ (mem_cons_of_mem _ (mem_cons_of_mem _ rest))

/-- A shared signal is computed once in the permanent gate list.
    Each reference to its stored value now has zero remaining cost. -/
theorem duplicate (ok : Ready src gs (u :: xs)) :
    ∃ pre : List Gate, pre.length = u.2 ∧
      Ready src (pre ++ gs) (reset u :: reset u :: xs) := by
  obtain ⟨pre,w,len,ev⟩ := ok u mem_cons_self []
  have saved : Can src (pre ++ gs) (reset u) := by
    intro front
    exact ⟨[],push front.length w,rfl,fun x =>
      (carry (pre ++ gs) front x (src x) w).trans (ev x)⟩
  refine ⟨pre,len,?_⟩
  intro t ht
  simp only [mem_cons] at ht
  rcases ht with rfl|rfl|rest
  · exact saved
  · exact saved
  · intro front
    simpa only [append_assoc] using ok t (mem_cons_of_mem _ rest) (front ++ pre)

/-- Lift a reordering of a list of values to the corresponding records. -/
theorem lift_perm {α β : Type} {f : α → β} {ts : List α} {fs hs : List β}
    (p : fs.Perm hs) (e : ts.map f = fs) :
    ∃ us : List α, us.map f = hs ∧ ts.Perm us := by
  induction p generalizing ts with
  | nil => exact ⟨ts,e,.refl _⟩
  | cons _ _ ih =>
    obtain ⟨a,as,rfl,rfl,ha⟩ := map_eq_cons_iff.mp e
    obtain ⟨bs,eq,pr⟩ := ih ha
    exact ⟨a::bs,by rw [map_cons,eq],pr.cons _⟩
  | swap =>
    obtain ⟨a,as,rfl,rfl,ha⟩ := map_eq_cons_iff.mp e
    obtain ⟨c,cs,rfl,rfl,hc⟩ := map_eq_cons_iff.mp ha
    exact ⟨c::a::cs,by rw [map_cons,map_cons,hc],.swap _ _ _⟩
  | trans _ _ i j =>
    obtain ⟨_,h,p⟩ := i e
    obtain ⟨_,d,q⟩ := j h
    exact ⟨_,d,p.trans q⟩

theorem cost_perm {ys : List Item} (p : xs.Perm ys) : cost xs = cost ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [cost,map_cons,sum_cons] at *; omega
  | swap => simp only [cost,map_cons,sum_cons]; omega
  | trans _ _ i j => exact i.trans j

private theorem finish_aux {fs : List (Signal Bits)}
    (s : Steps F b fs) (e : xs.map Prod.fst = fs) (ok : Ready src gs xs) :
    ∃ C : Circuit, C.gates.length+1 = gs.length + cost xs + xs.length + b ∧
      ∀ x, eval C x (src x) = F x := by
  induction s generalizing xs gs with
  | terminal =>
    obtain ⟨t,rfl,eq⟩ := map_eq_singleton_iff.mp e
    obtain ⟨pre,w,len,ev⟩ := ok t mem_cons_self []
    refine ⟨⟨pre ++ gs,w⟩,?_,?_⟩
    · simp only [length_append,len,cost,map_cons,map_nil,sum_cons,sum_nil,length_cons,length_nil]
      omega
    · rw [← eq]
      exact ev
  | @merge b g _ _ _ _ ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp e
    obtain ⟨v,vs,rfl,rfl,ev⟩ := map_eq_cons_iff.mp eu
    obtain ⟨C,l,h⟩ := ih (by rw [map_cons,ev]) (merge g ok)
    refine ⟨C,?_,h⟩
    simp only [cost,map_cons,sum_cons,both,length_cons] at l ⊢
    omega
  | duplicate _ ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp e
    obtain ⟨pre,len,ready⟩ := duplicate ok
    obtain ⟨C,l,h⟩ := ih (by rw [map_cons,map_cons,eu]) ready
    refine ⟨C,?_,h⟩
    simp only [cost,map_cons,sum_cons,reset,length_cons,length_append,len] at l ⊢
    omega
  | perm p _ ih =>
    obtain ⟨ys,eq,pr⟩ := lift_perm p e
    rw [cost_perm pr,pr.length_eq]
    exact ih eq (fun t ht => ok t (pr.mem_iff.mpr ht))

theorem finish (s : Steps F b (xs.map Prod.fst)) (ok : Ready src gs xs) :
    ∃ C : Circuit, C.gates.length+1 = gs.length + cost xs + xs.length + b ∧
      ∀ x, eval C x (src x) = F x :=
  finish_aux s rfl ok

end DeltaTokens
