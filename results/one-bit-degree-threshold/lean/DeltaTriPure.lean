import DeltaTriJoin

/- Reduction to product-only joins. We track the cost after one hidden
   bit has been set to an arbitrary affine form. A direct operand can
   be forced to a controlling value, saving a product. If the first
   join is affine, the next direct join must provide the saving. -/
namespace DeltaTriJoin
open DeltaTriPath DeltaTriRank List

def orient (r : Bool) (g : Signal) : Signal :=
  if r then fun x h k => g x k h else g

def Both (m : Nat) (f : Signal) : Prop := ∀ r, Mixed m (orient r f)
def Follows (g b : Signal) : Prop :=
  ∀ x h k l s, b x h k = b x l s → g x h k = g x l s

variable {m n d p i j : Nat} {f g l b u : Signal} {gs ls : List Signal}
    {is js : List Nat} {r : Bool} {L : V → Bool}

theorem Both.mk (mix : Mixed m f) (flip : Mixed m (fun x h k => f x k h)) : Both m f :=
  fun r => by cases r <;> first | exact mix | exact flip

theorem Follows.refl (g : Signal) : Follows g g := fun _ _ _ _ _ h => h

theorem Follows.trans (a : Follows f g) (e : Follows g b) : Follows f b :=
  fun x h k i j hh => a x h k i j (e x h k i j hh)

theorem Follows.join (a : Follows g b) (e : Follows l b) (op : Bool → Bool → Bool) :
    Follows (fun x h k => op (g x h k) (l x h k)) b :=
  fun x h k i j hh => by dsimp only;rw [a x h k i j hh,e x h k i j hh]

private theorem Follows.mix (a : Follows f b) (mix : Mixed m f) : Mixed m b := by
  obtain ⟨A,aff,h⟩ := mix
  refine ⟨A,aff,?_⟩
  intro x s
  rw [← h x s]
  have q : (f x s false ^^ f x s true) ≠ (f x (!s) false ^^ f x (!s) true) := by
    rw [h,h]
    simp
  exact (by decide +kernel : ∀ a b c d i j k l : Bool, (a ^^ b) ≠ (c ^^ d) →
    (i=j → a=b) → (i=k → a=c) → (i=l → a=d) → (j=k → b=c) → (j=l → b=d) →
    (i ^^ j) = (a ^^ b)) _ _ _ _ _ _ _ _ q
    (a x s false s true) (a x s false (!s) false) (a x s false (!s) true)
    (a x s true (!s) false) (a x s true (!s) true)

theorem Follows.both (a : Follows f b) (mix : Both m f) : Both m b := by
  intro r
  refine Follows.mix ?_ (mix r)
  intro x h k i j
  cases r with
  | false => exact a x h k i j
  | true => exact a x k h j i

/-- A join in signed product normal form. -/
def combine (a b c : Bool) (g l : Signal) : Signal :=
  fun x h k => (((g x h k ^^ a) && (l x h k ^^ b)) ^^ c)

inductive Clean (f : Signal) : List Signal → List Nat → Nat → Prop
| done {is : List Nat} : Clean f [f] is 0
| perm {gs gs' : List Signal} {is is' : List Nat} {d : Nat}
    (w : gs.Perm gs') (v : is.Perm is') (next : Clean f gs' is' d) :
    Clean f gs is d
| copy {gs : List Signal} {is : List Nat} {g : Signal} {d : Nat}
    (next : Clean f (g::g::gs) is d) : Clean f (g::gs) is d
| bit {gs : List Signal} {is : List Nat} {g : Signal} {d i : Nat} (c : Bool)
    (next : Clean f ((fun x h k => g x h k ^^ x i ^^ c)::gs) is d) :
    Clean f (g::gs) (i::is) d
| sign {gs : List Signal} {is : List Nat} {g : Signal} {d : Nat} (c : Bool)
    (next : Clean f ((fun x h k => g x h k ^^ c)::gs) is d) :
    Clean f (g::gs) is d
| join {gs : List Signal} {is : List Nat} {g l : Signal} {d : Nat} (a b c : Bool)
    (next : Clean f (combine a b c g l::gs) is d) :
    Clean f (g::l::gs) is (d+1)

private def Known (L : V → Bool) : Prop :=
  Affine L ∧ ∀ ts, Span ts (fun x _ => L x)
private theorem Known.bit (i : Nat) : Known (fun x => x i) :=
  ⟨Affine.raw i,fun _ => .raw i⟩
private theorem Known.const (c : Bool) : Known (fun _ => c) :=
  ⟨Affine.const c,fun _ => .fixed c⟩
private theorem Known.plus {A : V → Bool} (k : Known L) (b : Known A) :
    Known (fun x => L x ^^ A x) := ⟨k.1.add b.1,fun ts => .xor (k.2 ts) (b.2 ts)⟩

private def sub (r : Bool) (L : V → Bool) (g : Signal) : Fn :=
  fun x k => orient r g x (L x) k

private def Direct (g : Signal) : Prop :=
  ∃ (r : Bool) (L : V → Bool), Known L ∧ ∀ x h k, g x h k = ((if r then k else h) ^^ L x)

private def Ready (r : Bool) (L : V → Bool) (gs : List Signal) (p : Nat) : Prop :=
  ∃ ts, (∀ F q, Program F ts q → Program F [] (p+q)) ∧
    ∀ g ∈ gs, Span ts (sub r L g)

private theorem Ready.rank (h : Ready r L gs p) (kl : Known L)
    (hm : 1 ≤ m) (mix : Both m f) (mem : f ∈ gs) : m+1 ≤ p := by
  obtain ⟨ts,comp,ok⟩ := h
  obtain ⟨u,aff,coeff⟩ := mix r
  have prog := comp _ _ (.done (ok _ mem))
  exact DeltaTriRank.free prog.witness hm (kl.1.add aff) (fun x => coeff x (L x))

private theorem Direct.span {ts : List Fn} (h : Direct g) (kl : Known L) :
    Span ts (sub r L g) := by
  obtain ⟨s,K,hK,e⟩ := h
  unfold sub orient; cases r <;> cases s <;> simp only [e,Bool.false_eq_true,ite_false,ite_true]
  · exact .xor (kl.2 _) (hK.2 _)
  · exact .xor .hidden (hK.2 _)
  · exact .xor .hidden (hK.2 _)
  · exact .xor (kl.2 _) (hK.2 _)

private theorem initial (dr : ∀ g ∈ gs, Direct g) (kl : Known L) :
    Ready r L gs 0 := by
  refine ⟨[],fun F q e => by simpa using e,fun g hg => (dr g hg).span kl⟩

private theorem Direct.no (h : Direct g) (hm : 1 ≤ m) (mix : Both m g) : False := by
  have e := initial (gs:=[g]) (r:=false) (by simpa) (Known.const false)
  have := e.rank (Known.const false) hm mix mem_cons_self
  omega

private def Touch (gs ls : List Signal) :=
  ∀ u ∈ ls, ∃ g ∈ gs, ∃ A, Known A ∧ u = add g (lift A)

private theorem Touch.same (sublist : ls ⊆ gs) : Touch gs ls := by
  intro u hu
  refine ⟨u,sublist hu,_,Known.const false,?_⟩
  funext x h k
  simp [add,lift]

private theorem Touch.dup (g : Signal) (gs : List Signal) : Touch (g::gs) (g::g::gs) :=
  Touch.same (by intro u h; simp at h ⊢; grind)

private theorem Touch.head (g : Signal) (gs : List Signal) (kl : Known L) :
    Touch (g::gs) (add g (lift L)::gs) := by
  intro u hu
  rcases mem_cons.mp hu with rfl|hu
  · exact ⟨g,mem_cons_self,L,kl,rfl⟩
  · exact Touch.same (ls:=gs) (gs:=g::gs) (fun _ h => mem_cons_of_mem _ h) u hu

private theorem Touch.bit (g : Signal) (gs : List Signal) (i : Nat) (c : Bool) :
    Touch (g::gs) ((fun x h k => g x h k ^^ x i ^^ c)::gs) := by
  have h := Touch.head g gs ((Known.bit i).plus (Known.const c))
  unfold add lift at h
  simpa [Bool.xor_assoc] using h

private theorem Touch.direct (t : Touch gs ls) (dr : ∀ g ∈ gs, Direct g) :
    ∀ l ∈ ls, Direct l := by
  intro l hl
  obtain ⟨g,h,A,a,rfl⟩ := t l hl
  obtain ⟨r,L,k,e⟩ := dr g h
  refine ⟨r,_,k.plus a,?_⟩
  intro x h k
  simp [add,lift,e]

private theorem Ready.touch (h : Ready r L gs p) (t : Touch gs ls) :
    Ready r L ls p := by
  obtain ⟨ts,c,h⟩ := h
  refine ⟨ts,c,?_⟩
  intro u hu
  obtain ⟨g,hg,A,a,rfl⟩ := t u hu
  cases r <;> exact .xor (h _ hg) (a.2 _)


private def lin (a b c : Bool) (g l : Signal) : Signal :=
  fun x h k => (((g x h k && a) ^^ (l x h k && b)) ^^ c)

private theorem split_op (op : Bool → Bool → Bool) (g l : Signal) :
    (∃ a b c, (fun x h k => op (g x h k) (l x h k)) = lin a b c g l) ∨
    (∃ a b c, (fun x h k => op (g x h k) (l x h k)) = combine a b c g l) := by
  let tab := fun p q r s x y : Bool => if x then (if y then s else r) else (if y then q else p)
  have e : ∀ x y, op x y = tab (op false false) (op false true) (op true false)
      (op true true) x y := by intro x y; cases x <;> cases y <;> rfl
  have normal : ∀ p q r s,
      (∃ a b c, ∀ x y, tab p q r s x y = ((x && a) ^^ (y && b) ^^ c)) ∨
      (∃ a b c, ∀ x y, tab p q r s x y = (((x ^^ a) && (y ^^ b)) ^^ c)) := by
    unfold tab; decide +kernel
  rcases normal (op false false) (op false true) (op true false) (op true true) with
    ⟨a,b,c,v⟩|⟨a,b,c,v⟩
  · exact .inl ⟨a,b,c,funext fun x => funext fun h => funext fun k => (e _ _).trans (v _ _)⟩
  · exact .inr ⟨a,b,c,funext fun x => funext fun h => funext fun k => (e _ _).trans (v _ _)⟩

private theorem span_weaken {ts : List Fn} {F : Fn} (v : Span ts F) (G : Fn) :
    Span (G::ts) F := by
  induction v with
  | raw i => exact .raw i
  | hidden => exact .hidden
  | fixed c => exact .fixed c
  | prior h => exact .prior (mem_cons_of_mem _ h)
  | xor _ _ ih jh => exact .xor ih jh

private theorem span_mask {ts : List Fn} {F : Fn} (v : Span ts F) (c : Bool) :
    Span ts (fun x k => F x k && c) := by
  cases c with
  | false => simpa using (Span.fixed (gs:=ts) false)
  | true => simpa using v

private theorem Ready.lin (h : Ready r L (g::l::gs) p) (a b c : Bool) :
    Ready r L (lin a b c g l :: gs) p := by
  obtain ⟨ts,comp,ok⟩ := h
  have left := span_mask (ok g mem_cons_self) a
  have right := span_mask (ok l (by simp)) b
  refine ⟨ts,comp,?_⟩
  intro w hw
  rcases mem_cons.mp hw with rfl|hw
  · cases r <;> exact .xor (.xor left right) (.fixed c)
  · exact ok w (by simp [hw])

private theorem Ready.prod (h : Ready r L (g::l::gs) p) (a b c : Bool) :
    Ready r L (combine a b c g l :: gs) (p+1) := by
  obtain ⟨ts,comp,ok⟩ := h
  have left := Span.xor (ok g mem_cons_self) (.fixed a)
  have right := Span.xor (ok l (by simp)) (.fixed b)
  let W : Fn := fun x k => (sub r L g x k ^^ a) && (sub r L l x k ^^ b)
  refine ⟨W::ts,?_,?_⟩
  · intro F q e
    rw [show p+1+q = p+(q+1) by omega]
    exact comp _ _ (.step left right e)
  intro w hw
  rcases mem_cons.mp hw with rfl|hw
  · have s : Span (W::ts) W := .prior mem_cons_self
    cases r <;> exact .xor s (.fixed c)
  · exact span_weaken (ok w (by simp [hw])) _

private def Saved (gs : List Signal) (p : Nat) : Prop :=
  ∃ r L, Known L ∧ Ready r L gs p

private theorem Saved.touch (h : Saved gs p) (t : Touch gs ls) : Saved ls p := by
  obtain ⟨r,L,k,e⟩ := h
  exact ⟨r,L,k,e.touch t⟩

private theorem Saved.lin (h : Saved (g::l::gs) p) (a b c : Bool) :
    Saved (lin a b c g l :: gs) p := by
  obtain ⟨r,L,k,e⟩ := h
  exact ⟨r,L,k,e.lin a b c⟩

private theorem Saved.prod (h : Saved (g::l::gs) p) (a b c : Bool) :
    Saved (combine a b c g l :: gs) (p+1) := by
  obtain ⟨r,L,k,e⟩ := h
  exact ⟨r,L,k,e.prod a b c⟩

private theorem Saved.rank (h : Saved gs p) (hm : 1 ≤ m) (mix : Both m f)
    (mem : f ∈ gs) : m+1 ≤ p := by
  obtain ⟨r,L,k,e⟩ := h
  exact e.rank k hm mix mem

private theorem remaining (run : Recipe f gs is d) (hm : 1 ≤ m) (mix : Both m f)
    (paid : Saved gs p) : m+2 ≤ p+d+gs.length := by
  induction run generalizing p with
  | done =>
    have := paid.rank hm mix mem_cons_self
    simp
    omega
  | perm w _ _ ih =>
    rw [w.length_eq]
    exact ih (paid.touch (.same w.symm.subset))
  | copy _ ih =>
    have := ih (paid.touch (.dup _ _))
    simp only [length_cons] at this ⊢
    omega
  | bit c _ ih => exact ih (paid.touch (.bit _ _ _ c))
  | sign c _ ih => exact ih (paid.touch (.head _ _ (Known.const c)))
  | @join gs is g l d op _ ih =>
    rcases split_op op g l with ⟨a,b,c,e⟩|⟨a,b,c,e⟩
    · rw [e] at ih
      have := ih (paid.lin a b c)
      simp only [length_cons] at this ⊢
      omega
    · rw [e] at ih
      have := ih (paid.prod a b c)
      simp only [length_cons] at this ⊢
      omega

private def Free (gs : List Signal) (p : Nat) :=
  ∀ r L, Known L → Ready r L gs p

private theorem Free.save (h : Free gs p) : Saved gs p :=
  ⟨_,_,Known.const false,h false _ (Known.const false)⟩

private theorem Free.touch (h : Free gs p) (t : Touch gs ls) : Free ls p :=
  fun r L k => (h r L k).touch t

private theorem Free.prod (h : Free (g::l::gs) p) (a b c : Bool) :
    Free (combine a b c g l :: gs) (p+1) := fun r L k => (h r L k).prod a b c

private theorem Free.force (h : Free (g::l::gs) p) (a b c : Bool)
    (prim : Direct g ∨ Direct l) : Saved (combine a b c g l :: gs) p := by
  have kill {z : Signal} (k : Direct z) (s : Bool) :
      ∃ r L, Known L ∧ ∀ x j, sub r L z x j = s := by
    obtain ⟨r,A,ok,e⟩ := k
    refine ⟨r,_,ok.plus (Known.const s),?_⟩
    intro x j
    cases r <;> simp [sub,orient,e,Bool.xor_left_comm,Bool.xor_comm]
  obtain ⟨r,L,ok,eq⟩ : ∃ r L, Known L ∧ ∀ x j, sub r L (combine a b c g l) x j = c := by
    rcases prim with pr|pr
    · obtain ⟨r,L,ok,t⟩ := kill pr a
      refine ⟨r,L,ok,?_⟩
      intro x j
      specialize t x j
      cases r <;> simp [sub,orient] at t ⊢ <;> simp [combine,t]
    · obtain ⟨r,L,ok,t⟩ := kill pr b
      refine ⟨r,L,ok,?_⟩
      intro x j
      specialize t x j
      cases r <;> simp [sub,orient] at t ⊢ <;> simp [combine,t]
  obtain ⟨ts,comp,live⟩ := h r L ok
  refine ⟨r,L,ok,ts,comp,?_⟩
  intro u hu
  rcases mem_cons.mp hu with rfl|hu
  · rw [show sub r L (combine a b c g l) = fun _ _ => c from funext fun x => funext (eq x)]
    exact .fixed c
  exact live u (by simp [hu])

private def Guard (b : Signal) (gs : List Signal) : Prop :=
  ∀ u ∈ gs, Direct u ∨ Follows u b

private theorem Guard.touch (h : Guard b gs) (t : Touch gs ls) : Guard b ls := by
  intro u hu
  obtain ⟨g,hg,A,a,rfl⟩ := t u hu
  rcases h g hg with dr|fw
  · obtain ⟨r,L,k,e⟩ := dr
    refine .inl ⟨r,_,k.plus a,?_⟩
    intro x h k
    simp [add,lift,e]
  · right
    intro x h k i j e
    simp [add,lift,fw x h k i j e]

/-- When the very first join was affine, any later affine join or
    any product involving a direct input would undercut the rank bound.
    With neither, the first join must transmit all hidden information. -/
private theorem after_affine (run : Recipe f gs is d) (hm : 1 ≤ m) (mix : Both m f)
    (notB : ¬ Both m b) (guard : Guard b gs) (free : Free gs p)
    (cap : p+d+gs.length ≤ m+2) : False := by
  induction run generalizing p with
  | done =>
    rcases guard _ mem_cons_self with dr|e
    · exact dr.no hm mix
    exact notB (e.both mix)
  | perm w _ _ ih =>
    rw [w.length_eq] at cap
    exact ih (guard.touch (.same w.symm.subset)) (free.touch (.same w.symm.subset)) cap
  | copy _ ih =>
    exact ih (guard.touch (.dup _ _)) (free.touch (.dup _ _))
      (by simp only [length_cons] at cap ⊢; omega)
  | bit c _ ih => exact ih (guard.touch (.bit _ _ _ c)) (free.touch (.bit _ _ _ c)) cap
  | sign c _ ih =>
    exact ih (guard.touch (.head _ _ (Known.const c))) (free.touch (.head _ _ (Known.const c))) cap
  | @join gs is g l d op next ih =>
    rcases split_op op g l with ⟨a,y,c,e⟩|⟨a,y,c,e⟩
    · rw [e] at next
      have := remaining next hm mix (free.save.lin a y c)
      simp only [length_cons] at this cap
      omega
    rw [e] at next ih
    by_cases direct : Direct g ∨ Direct l
    · have := remaining next hm mix (free.force a y c direct)
      simp only [length_cons] at this cap
      omega
    have first := (guard g mem_cons_self).resolve_left (fun h => direct (.inl h))
    have second := (guard l (by simp)).resolve_left (fun h => direct (.inr h))
    apply ih _ (free.prod a y c) (by simp only [length_cons] at cap ⊢; omega)
    intro w hw
    rcases mem_cons.mp hw with rfl|hw
    · exact Or.inr (first.join second (fun s t => ((s ^^ a) && (t ^^ y)) ^^ c))
    exact guard w (by simp [hw])

private def State (gs : List Signal) (n : Nat) :=
  (n=0 ∧ ∀ g ∈ gs, Direct g) ∨ ∃ p, n=p+1 ∧ Saved gs p

private theorem State.touch (h : State gs n) (t : Touch gs ls) : State ls n := by
  rcases h with ⟨e,h⟩|⟨p,e,h⟩
  · exact .inl ⟨e,t.direct h⟩
  exact .inr ⟨p,e,h.touch t⟩

private theorem State.prod (h : State (g::l::gs) n) (a b c : Bool) :
    State (combine a b c g l::gs) (n+1) := by
  rcases h with ⟨rfl,h⟩|⟨p,rfl,h⟩
  · have free : Free (g::l::gs) 0 := fun _ _ k => initial h k
    exact .inr ⟨0,rfl,free.force a b c (.inl (h _ mem_cons_self))⟩
  exact .inr ⟨p+1,rfl,h.prod a b c⟩

private theorem no_affine {a y c : Bool} (run : Recipe f (lin a y c g l::gs) is d)
    (hm : 1 ≤ m) (mix : Both m f) (st : State (g::l::gs) n)
    (cap : n+d+(g::l::gs).length ≤ m+3) : False := by
  rcases st with ⟨rfl,h⟩|⟨p,rfl,h⟩
  · have free : Free (lin a y c g l::gs) 0 := fun _ _ k => (initial h k).lin a y c
    apply after_affine (b:=lin a y c g l) run hm mix _ _ free
      (by simp only [length_cons] at cap ⊢; omega)
    · intro both
      have := free.save.rank hm both mem_cons_self
      omega
    intro u hu
    rcases mem_cons.mp hu with rfl|hu
    · exact .inr (.refl _)
    exact .inl (h _ (by simp [hu]))
  have := remaining run hm mix (h.lin a y c)
  simp only [length_cons] at this cap
  omega

private theorem classify (run : Recipe f gs is d) (hm : 1 ≤ m) (mix : Both m f)
    (st : State gs n) (cap : n+d+gs.length ≤ m+3) :
    n+d+gs.length = m+3 ∧ Clean f gs is (d+gs.length-1) := by
  induction run generalizing n with
  | done =>
    rcases st with ⟨_,h⟩|⟨p,rfl,h⟩
    · exact False.elim ((h _ mem_cons_self).no hm mix)
    have := h.rank hm mix mem_cons_self
    exact ⟨by simp only [length_cons,length_nil] at cap ⊢; omega,.done⟩
  | perm w v _ ih =>
    rw [w.length_eq] at cap ⊢
    obtain ⟨e,cl⟩ := ih (st.touch (.same w.symm.subset)) cap
    exact ⟨e,.perm w v cl⟩
  | copy _ ih =>
    obtain ⟨e,cl⟩ := ih (st.touch (.dup _ _)) (by simp only [length_cons] at cap ⊢; omega)
    refine ⟨by simp only [length_cons] at e ⊢;omega,.copy ?_⟩
    simpa only [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cl
  | bit c _ ih =>
    obtain ⟨e,cl⟩ := ih (st.touch (.bit _ _ _ c)) cap
    exact ⟨e,.bit c cl⟩
  | sign c _ ih =>
    obtain ⟨e,cl⟩ := ih (st.touch (.head _ _ (Known.const c))) cap
    exact ⟨e,.sign c cl⟩
  | @join gs is g l d op next ih =>
    rcases split_op op g l with ⟨a,b,c,e⟩|⟨a,b,c,e⟩
    · rw [e] at next
      exact False.elim (no_affine next hm mix st cap)
    rw [e] at ih
    obtain ⟨eq,cl⟩ := ih (st.prod a b c) (by simp only [length_cons] at cap ⊢;omega)
    refine ⟨by simp only [length_cons] at eq ⊢;omega,?_⟩
    rw [show d+(g::l::gs).length-1 = d+(combine a b c g l::gs).length-1+1 by
      simp only [length_cons];omega]
    exact .join a b c cl

theorem pure_of_small (run : Recipe f [source,other] is d) (hm : 1 ≤ m)
    (mix : Both m f) (cap : d ≤ m+1) : d=m+1 ∧ Clean f [source,other] is (m+2) := by
  have st : State [source,other] 0 := by
    refine .inl ⟨rfl,?_⟩
    intro g hg
    simp only [mem_cons,not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨false,_,Known.const false,by simp [source]⟩
    · exact ⟨true,_,Known.const false,by simp [other]⟩
  obtain ⟨e,cl⟩ := classify run hm mix st (by simp only [length_cons,length_nil];omega)
  simp only [length_cons,length_nil] at e cl
  rw [show d+(0+1+1)-1=m+2 by omega] at cl
  exact ⟨by omega,cl⟩

/-- The mixed problem needs at least m+1 duplications. In fact the
    argument allows arbitrary repetitions of visible XOR operands. -/
theorem lower_mixed (hm : 1 ≤ m) (nd : is.Nodup)
    (mix : Mixed m f) (flip : Mixed m (fun x h k => f x k h))
    (run : Recipe f [source,other] is d) : m+1 ≤ d := by
  let _ := nd
  by_cases h : d ≤ m+1
  · exact Nat.le_of_eq (pure_of_small run hm (.mk mix flip) h).1.symm
  omega

end DeltaTriJoin
