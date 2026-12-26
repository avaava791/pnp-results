import DeltaTriPure

/- A live signal carries a path, not necessarily shortest. After two
   products either both products depend only on the first given the
   visible input, or all signals have paths containing at most one
   product. In the latter case the third product is the only possible
   exception. The common dependence then propagates to every signal
   for which no short path has been found. -/
namespace DeltaTriJoin
open DeltaTriPath DeltaTriRank List

variable {f g u v w l : Signal} {T U gs ls : List Signal} {is js : List Nat}
    {m n i k d : Nat} {r : Bool} {ms : List Mask} {e : Mask}

private def sign (g : Signal) (c : Bool) : Signal := fun x h k => g x h k ^^ c
private def bit (g : Signal) (i : Nat) (c : Bool) : Signal :=
  fun x h k => g x h k ^^ x i ^^ c

private def Av (T : List Signal) (g : Signal) : Prop :=
  ∀ r, Available (T.map (orient r)) (orient r g)

private theorem Av.sign (h : Av T g) (c : Bool) : Av T (sign g c) := by
  intro r
  cases r <;> exact .plus (h _) (.input (Affine.const c))

private theorem Av.bit (h : Av T g) (i : Nat) (c : Bool) : Av T (bit g i c) := by
  intro r
  cases r <;> exact .plus (.plus (h _) (.input (Affine.raw i))) (.input (Affine.const c))

private theorem av_prior (T : List Signal) (g : Signal) : Av (g::T) g :=
  fun _ => .prior mem_cons_self

private theorem av_weaken {ls : List Signal} {y : Signal} (a : Available ls y) (z : Signal) :
    Available (z::ls) y := by
  induction a with
  | left => exact .left
  | right => exact .right
  | input h => exact .input h
  | prior h => exact .prior (mem_cons_of_mem _ h)
  | plus _ _ ih jh => exact .plus ih jh

private theorem Av.next (h : Av T g) (z : Signal) : Av (z::T) g :=
  fun r => av_weaken (h r) _

private def Clear (is : List Nat) (ms : List Mask) :=
  ∀ i ∈ is, ∀ e ∈ ms, i ∉ e.support

private def empty (c : Bool) : Mask := ⟨[],nodup_nil,c⟩

/-- The current path has reversed masks ms. Its terminal affine mask e
    has not yet entered a product. The universal continuation encodes
    that the path can be extended through this particular prefix. -/
private def Low (T : List Signal) (is : List Nat) (g : Signal) (k : Nat) :=
  ∃ r b e ms, orient r g = add b (lift (Mask.val e)) ∧
    (e::ms).Pairwise Apart ∧ Clear is (e::ms) ∧ ms.length ≤ k ∧
    ∀ f ys n, Route f (T.map (orient r)) b ys n →
      Route f [] source (ms.reverse ++ ys) (T.length+n)

private theorem Low.start (h : orient r g = source) (is : List Nat) :
    Low [] is g 0 := by
  refine ⟨r,source,empty false,[],?_,by simp,?_,by simp,?_⟩
  · rw [h]
    funext x a b
    simp [add,lift,empty,Mask.val,parity]
  · simp [Clear,empty]
  intro f ys n path
  simpa using path

private theorem Low.route (h : Low T is g k) :
    ∃ r ms, Route (orient r g) [] source ms T.length ∧
      ms.Pairwise Apart ∧ ms.length ≤ k := by
  obtain ⟨r,b,e,ms,eq,sep,_,size,follow⟩ := h
  refine ⟨r,ms.reverse,?_,?_,by simpa⟩
  · simpa using follow _ _ _ (.done e.affine eq)
  rw [pairwise_reverse]
  apply (pairwise_cons.mp sep).2.imp
  intro a b h i hi hi'
  exact h i hi' hi

private theorem Low.cheap (h : Low T is g k) (hm : 1 ≤ m) (budget : T.length ≤ m+1) :
    ¬ Both m g := by
  intro both
  obtain ⟨r,ms,path,_,_⟩ := h.route
  have := product_count path (both r) hm
  omega

private theorem Low.short (h : Low T is g m) (budget : T.length ≤ m+2) :
    ¬ Both m g := by
  intro both
  obtain ⟨r,ms,path,sep,size⟩ := h.route
  have := length_bound path (both r) sep budget
  omega

private theorem Low.weak (h : Low T is g k) (sub : js ⊆ is) (le : k ≤ d) :
    Low T js g d := by
  obtain ⟨r,b,e,ms,eq,sep,fresh,size,follow⟩ := h
  exact ⟨r,b,e,ms,eq,sep,fun i hi => fresh i (sub hi),Nat.le_trans size le,follow⟩

private theorem Low.up (h : Low T is g k) : Low T is g (k+1) :=
  h.weak (fun _ hi => hi) (by omega)

private theorem Low.twist (h : Low T is g k) (c : Bool) : Low T is (sign g c) k := by
  obtain ⟨r,b,e,ms,eq,sep,fresh,size,follow⟩ := h
  refine ⟨r,b,⟨e.support,e.nodup,e.sign ^^ c⟩,ms,?_,?_,?_,size,follow⟩
  · have a : orient r (sign g c) = sign (orient r g) c := by cases r <;> rfl
    rw [a,eq]
    funext x h k
    simp [sign,add,lift,Mask.val]
  · obtain ⟨head,tail⟩ := pairwise_cons.mp sep
    exact pairwise_cons.mpr ⟨head,tail⟩
  intro i hi a ha
  rcases mem_cons.mp ha with rfl|ha
  · exact fresh i hi e mem_cons_self
  · exact fresh i hi _ (mem_cons_of_mem _ ha)

private theorem Low.raw (h : Low T (i::is) g k) (ni : i ∉ is) (c : Bool) :
    Low T is (bit g i c) k := by
  obtain ⟨r,b,e,ms,eq,sep,fresh,size,follow⟩ := h
  have ne : i ∉ e.support := fresh i mem_cons_self e mem_cons_self
  refine ⟨r,b,⟨i::e.support,nodup_cons.mpr ⟨ne,e.nodup⟩,e.sign ^^ c⟩,ms,
    ?_,?_,?_,size,follow⟩
  · have a : orient r (bit g i c) = bit (orient r g) i c := by cases r <;> rfl
    rw [a,eq]
    funext x h k
    simp [bit,add,lift,Mask.val,parity,Bool.xor_comm,Bool.xor_left_comm]
  · obtain ⟨head,tail⟩ := pairwise_cons.mp sep
    refine pairwise_cons.mpr ⟨?_,tail⟩
    intro a ha j hj
    rcases mem_cons.mp hj with rfl|hj
    · exact fresh _ mem_cons_self _ (mem_cons_of_mem _ ha)
    exact head _ ha j hj
  intro j hj a ha
  have t := fresh j (mem_cons_of_mem _ hj)
  rcases mem_cons.mp ha with rfl|ha
  · intro e
    rcases mem_cons.mp e with rfl|e
    · contradiction
    exact t _ mem_cons_self e
  exact t _ (mem_cons_of_mem _ ha)

private theorem orient_prod (r : Bool) (g l : Signal) :
    orient r (product g l) = product (orient r g) (orient r l) := by
  cases r <;> rfl

/-- A product off the selected path is paid in the global history. -/
private theorem Low.side (old : Low T is u k) (a : Av T g) (b : Av T l) :
    Low (product g l :: T) is u k := by
  obtain ⟨r,z,e,ms,eq,sep,fresh,size,follow⟩ := old
  refine ⟨r,z,e,ms,eq,sep,fresh,size,?_⟩
  intro f ys n h
  rw [map_cons,orient_prod] at h
  rw [length_cons,show T.length+1+n=T.length+(n+1) by omega]
  exact follow _ _ _ (.side (a r) (b r) h)

/-- On the selected path the terminal mask becomes the next product
    mask. Start the new terminal mask with empty support. -/
private theorem Low.hit (old : Low T is g k) (av : Av T l) :
    Low (product g l :: T) is (product g l) (k+1) := by
  obtain ⟨r,z,e,ms,eq,sep,fresh,size,follow⟩ := old
  refine ⟨r,orient r (product g l),empty false,e::ms,?_,?_,?_,by simp [size],?_⟩
  · funext x h k
    simp [add,lift,empty,Mask.val,parity]
  · exact pairwise_cons.mpr ⟨by simp [Apart,empty],sep⟩
  · intro i hi a ha
    rcases mem_cons.mp ha with rfl|ha
    · simp [empty]
    exact fresh _ hi _ ha
  intro f ys n h
  rw [map_cons,orient_prod,eq] at h
  rw [length_cons,show T.length+1+n=T.length+(n+1) by omega,reverse_cons,append_assoc,
    singleton_append]
  exact follow _ _ _ (.along (av r) h)

private theorem Low.hit_right (old : Low T is l k) (av : Av T g) :
    Low (product g l :: T) is (product g l) (k+1) := by
  rw [show product g l = product l g by funext x h k; exact Bool.and_comm _ _]
  exact old.hit av

/- Transfer of the old registers along a transition. A transfer need
   not be injective. Repeated uses of a signal cause no loss of paths. -/
private def Push (T U : List Signal) (is js : List Nat) (gs ls : List Signal) :=
  ∀ u ∈ ls, ∃ g ∈ gs, Follows u g ∧ (Av T g → Av U u) ∧
    ∀ k, Low T is g k → Low U js u k

private theorem Push.sub (T : List Signal) (w : ls ⊆ gs) (v : js ⊆ is) :
    Push T T is js gs ls :=
  fun u hu => ⟨u,w hu,.refl _,id,fun _ h => h.weak v (Nat.le_refl _)⟩

private theorem Push.dup (T : List Signal) (is : List Nat) (g : Signal) (gs : List Signal) :
    Push T T is is (g::gs) (g::g::gs) :=
  .sub _ (by intro u h; simp at h ⊢;grind) (fun _ h => h)

private theorem Push.twist (T : List Signal) (is : List Nat) (g : Signal) (gs : List Signal)
    (c : Bool) : Push T T is is (g::gs) (sign g c ::gs) := by
  intro u hu
  rcases mem_cons.mp hu with rfl|h
  · refine ⟨g,mem_cons_self,?_,fun h => h.sign c,fun _ h => h.twist c⟩
    intro x a b d e he
    simp [sign,he]
  exact ⟨u,mem_cons_of_mem _ h,.refl _,id,fun _ => id⟩

private theorem Push.raw (T : List Signal) (g : Signal) (gs : List Signal)
    (ni : i ∉ is) (c : Bool) : Push T T (i::is) is (g::gs) (bit g i c ::gs) := by
  intro u hu
  rcases mem_cons.mp hu with rfl|h
  · refine ⟨g,mem_cons_self,?_,fun h => h.bit i c,fun _ h => h.raw ni c⟩
    intro x a b d e he
    simp [bit,he]
  exact ⟨u,mem_cons_of_mem _ h,.refl _,id,
    fun _ old => old.weak (fun _ h => mem_cons_of_mem _ h) (Nat.le_refl _)⟩

private theorem Push.prod (is : List Nat) (a : Av T g) (b : Av T l) (w : ls ⊆ gs) :
    Push T (product g l::T) is is gs ls :=
  fun u hu => ⟨u,w hu,.refl _,fun h => h.next _,fun _ h => h.side a b⟩

private def Live (T gs : List Signal) := ∀ g ∈ gs, Av T g
private def Small (T : List Signal) (is : List Nat) (gs : List Signal) (k : Nat) :=
  ∀ g ∈ gs, Low T is g k
private def Shared (m : Nat) (T : List Signal) (is : List Nat) (gs : List Signal) (k : Nat) :=
  ∃ b, ¬Both m b ∧ ∀ g ∈ gs, Follows g b ∨ Low T is g k

private theorem Live.push (h : Live T gs) (t : Push T U is js gs ls) : Live U ls := by
  intro u hu
  obtain ⟨g,hg,_,a,_⟩ := t u hu
  exact a (h g hg)

private theorem Small.push (h : Small T is gs k) (t : Push T U is js gs ls) :
    Small U js ls k := by
  intro u hu
  obtain ⟨g,hg,_,_,a⟩ := t u hu
  exact a _ (h g hg)

private theorem Small.cons (h : Small T is gs k) (l : Low T is u k) :
    Small T is (u::gs) k := by
  intro g hg
  rcases mem_cons.mp hg with rfl|hg
  · exact l
  exact h _ hg

private theorem Small.up (h : Small T is gs k) : Small T is gs (k+1) :=
  fun _ hg => (h _ hg).up

private theorem Small.share (h : Small T is gs k) (bad : ¬Both m u) :
    Shared m T is (u::gs) k := by
  refine ⟨u,bad,?_⟩
  intro g hg
  rcases mem_cons.mp hg with rfl|hg
  · exact .inl (.refl _)
  exact .inr (h g hg)

private theorem Shared.push (h : Shared m T is gs k) (t : Push T U is js gs ls) :
    Shared m U js ls k := by
  obtain ⟨b,bad,old⟩ := h
  refine ⟨b,bad,?_⟩
  intro u hu
  obtain ⟨g,hg,dep,_,a⟩ := t u hu
  exact (old _ hg).imp (fun follows => dep.trans follows) (a _)

/-- After n+2 products, every live signal with no path of length ≤ n
    depends on the same non-mixed signal given the visible input. At
    the second product the alternative 'short' case is also possible. -/
private inductive Pace (m : Nat) (T : List Signal) (is : List Nat) (gs : List Signal) : Prop
| start (size : T.length = 0) (all : Small T is gs 0)
| first (size : T.length = 1) (all : Small T is gs 1) (one : Shared m T is gs 0)
| short (size : T.length = 2) (all : Small T is gs 1)
| main {n : Nat} (size : T.length = n+2) (one : Shared m T is gs n)

private theorem Pace.push (h : Pace m T is gs) (t : Push T T is js gs ls) :
    Pace m T js ls := by
  cases h with
  | start e a => exact .start e (a.push t)
  | first e a b => exact .first e (a.push t) (b.push t)
  | short e a => exact .short e (a.push t)
  | main e b => exact .main e (b.push t)

/-- New gate with two inputs, each giving a path to the output. -/
private structure JoinStep (T U : List Signal) (is : List Nat)
    (g l u : Signal) (gs : List Signal) : Prop where
  size : U.length = T.length+1
  old : Push T U is is (g::l::gs) gs
  left : ∀ k, Low T is g k → Low U is u (k+1)
  right : ∀ k, Low T is l k → Low U is u (k+1)
  dep : ∀ b, Follows g b → Follows l b → Follows u b

private theorem Shared.step (h : Shared m T is (g::l::gs) k)
    (j : JoinStep T U is g l u gs) :
    Shared m U is (u::gs) k ∨ (Low U is u (k+1) ∧ Shared m U is (u::gs) (k+1)) := by
  obtain ⟨b,bad,old⟩ := h
  have keep : ∀ y ∈ gs, Follows y b ∨ Low U is y k := by
    intro y hy
    obtain ⟨z,hz,d,_,p⟩ := j.old y hy
    exact (old _ hz).imp (fun h => d.trans h) (p _)
  have easy (v : Low U is u (k+1)) : Shared m U is (u::gs) (k+1) := by
    refine ⟨b,bad,?_⟩
    intro y hy
    rcases mem_cons.mp hy with rfl|hy
    · exact .inr v
    exact (keep y hy).imp_right (fun h => h.up)
  rcases old g mem_cons_self with a|a
  · rcases old l (by simp) with c|c
    · left
      refine ⟨b,bad,?_⟩
      intro y hy
      rcases mem_cons.mp hy with rfl|hy
      · exact .inl (j.dep _ a c)
      exact keep _ hy
    · exact .inr ⟨j.right _ c,easy (j.right _ c)⟩
  exact .inr ⟨j.left _ a,easy (j.left _ a)⟩

private theorem Pace.step (h : Pace m T is (g::l::gs)) (hm : 2 ≤ m)
    (j : JoinStep T U is g l u gs) : Pace m U is (u::gs) := by
  have next := j.size
  cases h with
  | start size all =>
    have y := j.left _ (all _ mem_cons_self)
    have rest := all.push j.old
    exact .first (by omega) (rest.up.cons y) (rest.share (y.cheap (by omega) (by omega)))
  | first size all one =>
    rcases one.step j with both|⟨y,_⟩
    · exact .main (by omega) both
    exact .short (by omega) ((all.push j.old).cons y)
  | short size all =>
    have y := j.left _ (all _ mem_cons_self)
    exact .main (by omega) ((all.push j.old).share (y.cheap (by omega) (by omega)))
  | @main n size one =>
    rcases one.step j with both|⟨_,both⟩
    · obtain ⟨b,bad,h⟩ := both
      exact .main (n:=n+1) (by omega)
        ⟨b,bad,fun g hg => (h g hg).imp_right (fun e => e.up)⟩
    exact .main (by omega) both

private theorem joinStep (a b c : Bool) (live : Live T (g::l::gs)) (is : List Nat) :
    JoinStep T (product (sign g a) (sign l b)::T) is g l (combine a b c g l) gs ∧
    Live (product (sign g a) (sign l b)::T) (combine a b c g l::gs) := by
  have x := (live g mem_cons_self).sign a
  have y := (live l (by simp)).sign b
  have old := Push.prod is x y (ls:=gs) (gs:=g::l::gs) (fun _ h => by simp [h])
  refine ⟨⟨rfl,old,?_,?_,?_⟩,?_⟩
  · exact fun k h => ((h.twist a).hit y).twist c
  · exact fun k h => ((h.twist b).hit_right x).twist c
  · exact fun _ h r => h.join r (fun p q => ((p ^^ a) && (q ^^ b)) ^^ c)
  intro u hu
  rcases mem_cons.mp hu with rfl|hu
  · exact (av_prior _ (product (sign g a) (sign l b))).sign c
  exact live.push old u hu

private theorem Pace.finish (h : Pace m T is [f]) (hm : 2 ≤ m) (mix : Both m f)
    (size : T.length = m+2) : False := by
  cases h with
  | start => omega
  | first => omega
  | short => omega
  | @main n eq one =>
    have e : n=m := by omega
    subst n
    obtain ⟨b,bad,h⟩ := one
    rcases h _ mem_cons_self with dep|low
    · exact bad (dep.both mix)
    exact low.short (by omega) mix

private theorem exclude (run : Clean f gs is d) (hm : 2 ≤ m) (mix : Both m f)
    (nd : is.Nodup) (live : Live T gs) (pace : Pace m T is gs)
    (total : T.length+d = m+2) : False := by
  induction run generalizing T with
  | done => exact pace.finish hm mix total
  | perm w v _ ih =>
    have t := Push.sub T w.symm.subset v.symm.subset
    exact ih (v.nodup_iff.mp nd) (live.push t) (pace.push t) total
  | @copy gs is g d _ ih =>
    exact ih nd (live.push (.dup _ is _ _)) (pace.push (.dup _ is _ _)) total
  | bit c _ ih =>
    obtain ⟨ni,nd⟩ := nodup_cons.mp nd
    exact ih nd (live.push (.raw _ _ _ ni c)) (pace.push (.raw _ _ _ ni c)) total
  | @sign gs is g d c _ ih =>
    exact ih nd (live.push (.twist _ is _ _ c)) (pace.push (.twist _ is _ _ c)) total
  | @join gs is g l d a b c _ ih =>
    obtain ⟨j,next⟩ := joinStep a b c live is
    exact ih nd next (pace.step hm j) (by rw [j.size];omega)

/-- With each visible input entering the marked wires by XOR at most
    once, the mixed specialization of a shifted encoder needs at least
    m+2 duplications. Arbitrary binary joins and free negations are
    allowed, including joins of two copies of one signal. -/
theorem lower (hm : 2 ≤ m) (nd : is.Nodup) (mix : Mixed m f)
    (flip : Mixed m (fun x h k => f x k h)) (run : Recipe f [source,other] is d) :
    m+2 ≤ d := by
  by_cases cap : d ≤ m+1
  · have both := Both.mk mix flip
    obtain ⟨_,cl⟩ := pure_of_small run (by omega) both cap
    have live : Live [] [source,other] := by
      intro g hg r
      simp only [mem_cons,not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl <;> cases r <;> first | exact .left | exact .right
    have pace : Pace m [] is [source,other] := by
      apply Pace.start rfl
      intro g hg
      simp only [mem_cons,not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      · exact .start (r:=false) rfl _
      · exact .start (r:=true) rfl _
    exact False.elim (exclude cl hm both nd live pace (by simp))
  omega

end DeltaTriJoin
