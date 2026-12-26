import DeltaTriRank

/- The path obstruction after a mixed slice has been fixed. The path is
   marked in a topological list of products. Other products may use any
   earlier products, including products on the path, with free affine
   operations. The visible masks are signed parities with disjoint supports. -/
namespace DeltaTriPath
open List HalfFamily DeltaTriRank
open DeltaTri (sums)

abbrev Signal := V → Bool → Bool → Bool

def source : Signal := fun _ h _ => h
def other : Signal := fun _ _ k => k
def lift (u : V → Bool) : Signal := fun x _ _ => u x
def product (u v : Signal) : Signal := fun x h k => u x h k && v x h k
def add (u v : Signal) : Signal := fun x h k => u x h k ^^ v x h k

def parity : List Nat → V → Bool
  | [], _ => false
  | i::is,x => x i ^^ parity is x

structure Mask where
  support : List Nat
  nodup : support.Nodup
  sign : Bool

def Mask.val (m : Mask) (x : V) := parity m.support x ^^ m.sign
def Apart (u v : Mask) := ∀ i ∈ u.support, i ∉ v.support

/-- Free affine forms in the two hidden bits, visible inputs, and the
    products already computed. -/
inductive Available (gs : List Signal) : Signal → Prop
| left : Available gs source
| right : Available gs other
| input {u : V → Bool} (aff : Affine u) : Available gs (lift u)
| prior {g : Signal} (mem : g ∈ gs) : Available gs g
| plus {u v : Signal} : Available gs u → Available gs v → Available gs (add u v)

/-- Outputs are unsigned products. Complementations may be absorbed into
    the next mask, into an affine operand, or into the trailing XOR. -/
def gate (u : Signal) (e : Mask) (v : Signal) := product (add u (lift e.val)) v

/-- Route f gs u ms n denotes a continuation with n remaining products,
    gs the previous products and u the latest signal on the chosen path.
    An off-path product consumes one unit but does not shorten ms. A
    path product consumes the next mask and updates the path signal. -/
inductive Route (f : Signal) : List Signal → Signal → List Mask → Nat → Prop
| done {gs : List Signal} {u : Signal} {tail : V → Bool}
    (aff : Affine tail) (eq : f = add u (lift tail)) : Route f gs u [] 0
| side {gs : List Signal} {u l r : Signal} {ms : List Mask} {n : Nat}
    (lhs : Available gs l) (rhs : Available gs r)
    (next : Route f (product l r :: gs) u ms n) : Route f gs u ms (n+1)
| along {gs : List Signal} {u r : Signal} {e : Mask} {ms : List Mask} {n : Nat}
    (rhs : Available gs r)
    (next : Route f (gate u e r :: gs) (gate u e r) ms n) : Route f gs u (e::ms) (n+1)

/-- The coefficient in the remaining hidden variable. The term independent
    of that bit can be an arbitrary Boolean function of x and h. -/
def Mixed (m : Nat) (f : Signal) : Prop :=
  ∃ u, Affine u ∧ ∀ x h,
    (f x h false ^^ f x h true) = (sums m 1 x ^^ (h ^^ u x))

variable {f u v : Signal} {e : Mask} {gs : List Signal} {ms : List Mask}
    {p m n i : Nat} {cs : List (V → Bool)} {L : V → Bool}

private theorem parity_affine (s : List Nat) : Affine (parity s) := by
  induction s with
  | nil => exact Affine.const false
  | cons i s ih => exact (Affine.raw i).add ih

theorem Mask.affine (e : Mask) : Affine e.val :=
  (parity_affine e.support).add (Affine.const e.sign)

private def toggle (x : V) (i : Nat) : V := fun j => if i=j then !x j else x j

private theorem toggle_out {s : List Nat} (x : V) (no : i ∉ s) :
    parity s (toggle x i) = parity s x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [mem_cons,not_or] at no
    rw [parity,parity,ih no.2]
    simp [toggle,no.1]

private theorem toggle_in {s : List Nat} (x : V) (nd : s.Nodup) (yes : i ∈ s) :
    parity s (toggle x i) = !parity s x := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    obtain ⟨no,nd⟩ := nodup_cons.mp nd
    rw [parity,parity]
    rcases mem_cons.mp yes with rfl|mem
    · rw [toggle_out x no];simp [toggle]
    · have h : i ≠ j := by intro e;subst i;contradiction
      rw [ih nd mem];simp [toggle,h]

theorem compatible (sep : ms.Pairwise Apart) (live : ∀ a ∈ ms, a.support ≠ []) :
    ∃ x, Satisfies (ms.map Mask.val) x := by
  induction ms with
  | nil => exact ⟨fun _ => false,by simp [Satisfies]⟩
  | cons e ms ih =>
    obtain ⟨disj,nd⟩ := pairwise_cons.mp sep
    obtain ⟨x,ok⟩ := ih nd (fun a ha => live a (mem_cons_of_mem _ ha))
    obtain ⟨i,hi⟩ := exists_mem_of_ne_nil _ (live e mem_cons_self)
    rw [map_cons]
    cases h : e.val x with
    | false =>
      refine ⟨x,?_⟩
      intro a ha
      rcases mem_cons.mp ha with rfl|mem
      · exact h
      exact ok a mem
    | true =>
      refine ⟨toggle x i,?_⟩
      intro a ha
      rcases mem_cons.mp ha with rfl|mem
      · unfold Mask.val at h ⊢
        rw [toggle_in x e.nodup hi,Bool.not_xor,h];rfl
      · obtain ⟨b,hb,rfl⟩ := mem_map.mp mem
        unfold Mask.val
        rw [toggle_out x (disj b hb i hi)]
        exact ok b.val (mem_map.mpr ⟨b,hb,rfl⟩)

/-- Choose the maximal initial run of nonconstant masks. -/
private def Bad : List Mask → Prop
  | [] => True
  | a::_ => a.support = []

private theorem split_masks (xs : List Mask) :
    ∃ ys zs, xs = ys ++ zs ∧ (∀ a ∈ ys, a.support ≠ []) ∧ Bad zs := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,trivial⟩
  | cons a xs ih =>
    by_cases h : a.support = []
    · exact ⟨[],a::xs,rfl,by simp,h⟩
    obtain ⟨ys,zs,rfl,live,bad⟩ := ih
    refine ⟨a::ys,zs,rfl,?_,bad⟩
    intro b hb
    rcases mem_cons.mp hb with rfl|hb
    · exact h
    exact live b hb

/- A table records the two arguments of each paid product. A wire only
   needs to agree with its representative on the imposed equations. This
   permits dropping the forced path products without assuming anything
   about the chosen continuation on other inputs. -/
private structure Table (p : Nat) where
  key : V → Bool → Bits
  len : ∀ x k, (key x k).length = 2*p

private def Valid {p : Nat} (d : Table p) (F : Fn) :=
  ∀ x y a b, d.key x a = d.key y b → Law F x y a b

private def On (L : V → Bool) (cs : List (V → Bool)) {p : Nat} (d : Table p)
    (f : Signal) :=
  ∃ F, Valid d F ∧ ∀ x k, Satisfies cs x → F x k = f x (L x) k

private def Ready (L : V → Bool) (cs : List (V → Bool)) {p : Nat} (d : Table p)
    (gs : List Signal) := ∀ g ∈ gs, On L cs d g

variable {d : Table p}

private theorem On.input {g : V → Bool} (aff : Affine g) :
    On L cs d (lift g) :=
  ⟨fun x _ => g x,fun _ _ _ _ _ z _ => aff z _ _,fun _ _ _ => rfl⟩

private theorem On.plus (a : On L cs d u) (b : On L cs d v) :
    On L cs d (add u v) := by
  obtain ⟨A,valA,ha⟩ := a
  obtain ⟨B,valB,hb⟩ := b
  refine ⟨fun x k => A x k ^^ B x k,?_,?_⟩
  · intro x y i j eq z s
    dsimp only
    rw [valA x y i j eq z s,valB x y i j eq z s]
    simp only [Bool.xor_comm,Bool.xor_left_comm]
  · intro x k hx
    dsimp only [add];rw [ha x k hx,hb x k hx]

private theorem Ready.use (ready : Ready L cs d gs) (aff : Affine L)
    (h : Available gs u) : On L cs d u := by
  induction h with
  | left => exact ⟨fun x _ => L x,fun _ _ _ _ _ z _ => aff z _ _,fun _ _ _ => rfl⟩
  | right => exact ⟨fun _ k => k,fun _ _ _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  | input h => exact On.input h
  | prior h => exact ready _ h
  | plus _ _ a b => exact a.plus b

private theorem Ready.cons (ready : Ready L cs d gs) (a : On L cs d u) :
    Ready L cs d (u::gs) := by
  intro g hg
  rcases mem_cons.mp hg with rfl|h
  · exact a
  exact ready g h

private theorem Ready.pay (ready : Ready L cs d gs)
    (a : On L cs d u) (b : On L cs d v) :
    ∃ d' : Table (p+1), Ready L cs d' (product u v :: gs) ∧
      ∀ g, On L cs d g → On L cs d' g := by
  obtain ⟨A,va,ha⟩ := a
  obtain ⟨B,vb,hb⟩ := b
  let d' : Table (p+1) := ⟨fun x s => A x s :: B x s :: d.key x s,
    fun x s => by rw [length_cons,length_cons,d.len];omega⟩
  have pass (g : Signal) (ok : On L cs d g) : On L cs d' g := by
    obtain ⟨G,valid,e⟩ := ok
    exact ⟨G,fun x y i j eq =>
      valid x y i j (cons.inj (cons.inj eq).2).2,e⟩
  refine ⟨d',?_,pass⟩
  have tail : Ready L cs d' gs := fun g hg => pass g (ready _ hg)
  apply tail.cons
  refine ⟨fun x s => A x s && B x s,?_,fun x s hx =>
    by dsimp only [product];rw [ha x s hx,hb x s hx]⟩
  intro x y i j eq z s
  obtain ⟨l,h⟩ := List.cons.inj eq
  obtain ⟨r,e⟩ := List.cons.inj h
  dsimp only
  rw [va x y i j e z s,vb x y i j e z s,l,r]
  simp

private def Fits (f : Signal) (L : V → Bool) (cs : List (V → Bool)) (k : Nat) :=
  ∃ F, Witness F k ∧ ∀ x s, Satisfies cs x → F x s = f x (L x) s

private theorem On.fits (ok : On L cs d f) : Fits f L cs p := by
  obtain ⟨F,h,e⟩ := ok
  exact ⟨F,⟨d.key,d.len,h⟩,e⟩

private theorem Route.finish (path : Route f gs u ms n) (aff : Affine L)
    (ready : Ready L cs d gs) (known : On L cs d u) : Fits f L cs (p+n) := by
  induction path generalizing p with
  | done h e =>
    subst f
    exact (known.plus (On.input h)).fits
  | @side gs u l r ms n a b _ ih =>
    obtain ⟨d',live,pass⟩ := ready.pay (ready.use aff a) (ready.use aff b)
    rw [show p+(n+1) = p+1+n by omega]
    exact ih live (pass _ known)
  | @along gs u r e ms n b _ ih =>
    obtain ⟨d',live,_⟩ := ready.pay (known.plus (On.input e.affine)) (ready.use aff b)
    rw [show p+(n+1) = p+1+n by omega]
    exact ih live (live _ mem_cons_self)

/-- The incoming path signal equals the first mask. The later masks
    in the chosen run are forced to zero by visible equations. -/
private def Pinned (L : V → Bool) (cs : List (V → Bool)) (u : Signal) :
    List Mask → Prop
  | [] => ∀ x k, Satisfies cs x → u x (L x) k = false
  | e::ys => (∀ x k, Satisfies cs x → u x (L x) k = e.val x) ∧
      ∀ a ∈ ys, ∀ x, Satisfies cs x → a.val x = false

private theorem fixed {c : Bool} (h : ∀ x k, Satisfies cs x → u x (L x) k = c) :
    On L cs d u :=
  ⟨fun _ _ => c,fun _ _ _ _ _ _ _ => by cases c <;> rfl,fun x k hx => (h x k hx).symm⟩

private theorem Pinned.next {ys : List Mask} (pin : Pinned L cs u (e::ys))
    (r : Signal) :
    (∀ x k, Satisfies cs x → gate u e r x (L x) k = false) ∧
    Pinned L cs (gate u e r) ys := by
  rw [Pinned] at pin
  have kill (x k) (hx : Satisfies cs x) : gate u e r x (L x) k = false := by
    simp [gate,product,add,lift,pin.1 x k hx]
  refine ⟨kill,?_⟩
  cases ys with
  | nil => exact kill
  | cons a xs =>
    rw [Pinned]
    refine ⟨fun x k hx => (kill x k hx).trans (pin.2 a mem_cons_self x hx).symm,?_⟩
    exact fun z hz => pin.2 z (mem_cons_of_mem _ hz)

private theorem collapse (pin : Pinned L cs u []) (bad : e.support = [])
    (ok : On L cs d v) : On L cs d (gate u e v) := by
  rw [Pinned] at pin
  cases h : e.sign with
  | false =>
    apply fixed (c:=false)
    intro x k hx
    simp [gate,product,add,lift,pin x k hx,Mask.val,bad,parity,h]
  | true =>
    obtain ⟨F,val,eq⟩ := ok
    refine ⟨F,val,fun x k hx => ?_⟩
    simp [gate,product,add,lift,pin x k hx,Mask.val,bad,parity,h,eq x k hx]

/-- If the first constant mask is reached, that product becomes at most
    affine and costs no extra product. If the path has ended, the output
    is visible on the entire restricted set, so even the off-path products
    can be omitted. -/
private theorem cost {ys zs : List Mask} (path : Route f gs u ms n)
    (aff : Affine L) (ready : Ready L cs d gs) (split : ms = ys ++ zs)
    (pin : Pinned L cs u ys) (bad : Bad zs) :
    Fits f L cs 0 ∨ ∃ q, Fits f L cs q ∧ q + ys.length + 1 ≤ p+n := by
  induction path generalizing p ys with
  | @done gs u tail ht eq =>
    have emp := append_eq_nil_iff.mp split.symm
    subst f
    rw [emp.1,Pinned] at pin
    left
    refine ⟨fun x _ => tail x,⟨fun _ _ => [],fun _ _ => rfl,?_⟩,?_⟩
    · intro x y a b _ z _
      exact ht z x y
    · intro x k hx
      simp [add,lift,pin x k hx]
  | @side gs u l r ms n a b _ ih =>
    obtain ⟨d',live,_⟩ := ready.pay (ready.use aff a) (ready.use aff b)
    rw [show p+(n+1) = p+1+n by omega]
    exact ih live split pin
  | @along gs u r e ms n b next ih =>
    cases ys with
    | nil =>
      rw [nil_append] at split
      rw [← split,Bad] at bad
      have z := collapse pin bad (ready.use aff b)
      exact .inr ⟨_,next.finish aff (ready.cons z) z,by simp [Nat.add_assoc]⟩
    | cons y ys =>
      rw [cons_append] at split
      obtain ⟨rfl,same⟩ := List.cons.inj split
      obtain ⟨kill,now⟩ := pin.next r
      rcases ih (ready.cons (fixed kill)) same now with a|⟨q,hq,bound⟩
      · exact Or.inl a
      · exact Or.inr ⟨q,hq,by rw [length_cons];omega⟩

private theorem Fits.rank (h : Fits f L cs p) (mix : Mixed m f)
    (aff : Affine L) (size : cs.length < m) (forms : ∀ g ∈ cs, Affine g)
    (sol : ∃ z, Satisfies cs z) : m+1 ≤ p + cs.length := by
  obtain ⟨F,w,eq⟩ := h
  obtain ⟨a,affA,target⟩ := mix
  apply DeltaTriRank.lower w size forms sol (aff.add affA)
  intro x hx
  rw [eq x false hx,eq x true hx,target]

private theorem no_empty (path : Route f gs source [] n) (mix : Mixed m f) : False := by
  obtain ⟨a,_,target⟩ := mix
  induction n generalizing gs with
  | zero =>
    cases path with
    | done _ eq =>
      have one := target (fun _ => false) true
      have zero := target (fun _ => false) false
      simp [eq,add,source,lift] at one zero
      exact one zero
  | succ _ ih =>
    cases path with
    | side _ _ later => exact ih later

/-- Set the path source to the first mask. This eliminates one product
    regardless of how any off-path products use the original source. -/
private theorem save (path : Route f gs source (e::ms) n)
    (ready : Ready e.val [] d gs) :
    ∃ q, Fits f e.val [] q ∧ q+1 ≤ p+n := by
  induction n generalizing gs p with
  | zero => cases path
  | succ n ih =>
    cases path with
    | side a b later =>
      obtain ⟨d',live,_⟩ := ready.pay (ready.use e.affine a) (ready.use e.affine b)
      rw [show p+(n+1) = p+1+n by omega]
      exact ih later live
    | @along _ _ r _ _ _ _ later =>
      have z : On e.val [] d (gate source e r) :=
        fixed (c:=false) (fun _ _ _ => by simp [gate,product,add,lift,source])
      exact ⟨_,later.finish e.affine (ready.cons z) z,by omega⟩

/-- The mixed coefficient forces at least m+2 products in a program
    having any such path. No disjointness assumption is required here. -/
theorem product_count (path : Route f [] source ms n) (mix : Mixed m f)
    (pos : 0 < m) : m+2 ≤ n := by
  cases ms with
  | nil => exact False.elim (no_empty path mix)
  | cons e xs =>
    let init : Table 0 := ⟨fun _ _ => [],fun _ _ => rfl⟩
    have start : Ready e.val [] init [] := fun _ h => False.elim (not_mem_nil h)
    obtain ⟨q,h,c⟩ := save path start
    have bnd := h.rank mix e.affine pos (by simp) ⟨fun _ => false,by simp [Satisfies]⟩
    rw [length_nil] at bnd
    omega

/-- The second through (m+1)-st path masks must have nonempty
    support. Encountering a constant earlier would save a further
    product without using another visible constraint. -/
theorem run_bound (path : Route f [] source ms n) (mix : Mixed m f)
    (sep : ms.Pairwise Apart) (budget : n ≤ m+2) :
    ∃ e ys zs, ms = e::(ys ++ zs) ∧ (∀ a ∈ ys, a.support ≠ []) ∧ m ≤ ys.length := by
  cases ms with
  | nil => exact False.elim (no_empty path mix)
  | cons e xs =>
    obtain ⟨ys,zs,split,live,bad⟩ := split_masks xs
    subst xs
    refine ⟨e,ys,zs,rfl,live,Nat.le_of_not_gt ?_⟩
    intro short
    let cs := ys.map Mask.val
    have len : cs.length = ys.length := length_map _
    have size : cs.length < m := by omega
    have forms : ∀ g ∈ cs, Affine g := by
      intro g hg
      obtain ⟨z,_,rfl⟩ := mem_map.mp hg
      exact z.affine
    have disj := (pairwise_append.mp (pairwise_cons.mp sep).2).1
    have sol : ∃ z, Satisfies cs z := compatible disj live
    let init : Table 0 := ⟨fun _ _ => [],fun _ _ => rfl⟩
    have start : Ready e.val cs init [] := fun _ h => False.elim (not_mem_nil h)
    have pin : Pinned e.val cs source (e::ys) := by
      rw [Pinned]
      exact ⟨fun _ _ _ => rfl,fun a ha x hx => hx _ (mem_map.mpr ⟨a,ha,rfl⟩)⟩
    rcases cost (ys:=e::ys) path e.affine start (by rw [cons_append]) pin bad with
      h|⟨q,h,c⟩
    · have := h.rank mix e.affine size forms sol
      omega
    · have := h.rank mix e.affine size forms sol
      rw [length_cons] at c
      omega

/-- Section 7. A selected path from the first hidden source to the
    output contains at least m+1 products. Either hidden source may be
    used as the first one by exchanging their names in the mixed form.
    The choice of path and its disjoint supports are hypotheses here. -/
theorem length_bound (path : Route f [] source ms n) (mix : Mixed m f)
    (sep : ms.Pairwise Apart) (budget : n ≤ m+2) :
    m+1 ≤ ms.length := by
  obtain ⟨e,ys,zs,rfl,_,len⟩ := run_bound path mix sep budget
  rw [length_cons,length_append]
  omega

end DeltaTriPath
