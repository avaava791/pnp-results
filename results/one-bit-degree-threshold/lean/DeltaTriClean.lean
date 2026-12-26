import DeltaTriTight

/- The visible wires have not yet been read. A marked wire is independent
   of all of them, including when two visible coordinates change together. -/
namespace DeltaTriTight
open List DeltaBase DeltaTriPrune

abbrev vis (ts : List Tag) := ts.filterMap Sum.getLeft?
abbrev known (ts : List Tag) := ts.filterMap Sum.getRight?
variable {N b i j : Nat} {ts ys : List Tag} {u v f : Wire} {g : Op}

def Quiet (l : List Nat) (u : Wire) :=
  ∀ x y : Point, x.2 = y.2 → (∀ i, i ∉ l → raw i x = raw i y) → u x = u y

structure Clean (N : Nat) (ts : List Tag) : Prop where
  nd : (vis ts).Nodup
  bd : ∀ i ∈ vis ts, i < N
  apart : ∀ u ∈ known ts, Quiet (vis ts) u

def Locks (N : Nat) (f : Wire) (b : Nat) (ts : List Tag) :=
  ∀ i < N, ∀ t : Bool, ∃ r, raw i ∘ r = (fun _ => t) ∧ Varies (f ∘ r) ∧ Tight r f b ts

def Single (N : Nat) (f : Wire) :=
  ∀ i < N, ∃ x y : Point, x.2 = y.2 ∧ (∀ j, j ≠ i → raw j x = raw j y) ∧ f x ≠ f y

def Separate (N : Nat) (f : Wire) :=
  ∀ i < N, ∀ j < N, i ≠ j → ∀ g : Op, ∃ x y : Point, x.2 = y.2 ∧
    (∀ l, l ≠ i → l ≠ j → raw l x = raw l y) ∧
    g (raw i x) (raw j x) = g (raw i y) (raw j y) ∧ f x ≠ f y

theorem Separate.single (sep : Separate N f) (room : 2 ≤ N) : Single N f := by
  intro i hi
  obtain ⟨j,hj,ne⟩ : ∃ j < N, i ≠ j :=
    if e : i=0 then ⟨1,by omega,by omega⟩ else ⟨0,by omega,e⟩
  obtain ⟨x,y,s,r,t,v⟩ := sep _ hi _ hj ne (fun _ b => b)
  exact ⟨x,y,s,fun l d => if e : l=j then e.symm ▸ t else r l d e,v⟩

theorem input_vis (N : Nat) : vis (input N) = range N := by
  change filterMap Sum.getLeft? ((range N).map (Sum.inl : Nat → Tag)) = _
  rw [filterMap_map]
  exact filterMap_some

theorem input_known (N : Nat) : known (input N) = [h,k] := by
  suffices filterMap Sum.getRight? ((range N).map (Sum.inl : Nat → Tag)) = [] by
    change h :: k :: _ = _
    rw [this]
  rw [filterMap_map]
  simp [Function.comp_def,Sum.getRight?]

theorem input_clean (N : Nat) : Clean N (input N) := by
  constructor
  · rw [input_vis]; exact nodup_range
  · rw [input_vis]; exact fun _ => mem_range.mp
  · rw [input_known]
    intro u hu x y e _
    simp only [mem_cons,not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e

theorem Clean.perm (c : Clean N ts) (p : ts.Perm ys) : Clean N ys := by
  have v := p.filterMap Sum.getLeft?
  refine ⟨v.nodup_iff.mp c.nd,fun i hi => c.bd _ (v.mem_iff.mpr hi),?_⟩
  intro u hu x y e d
  exact c.apart u ((p.filterMap _).mem_iff.mpr hu) x y e
    (fun i hi => d i (fun a => hi (v.mem_iff.mpr a)))

theorem Locks.perm (l : Locks N f b ts) (p : ts.Perm ys) : Locks N f b ys := by
  intro i hi t
  obtain ⟨r,a,v,q⟩ := l i hi t
  exact ⟨r,a,v,q.perm p⟩

theorem Locks.merge {t : Tag} (l : Locks N f b (.inr u::t::ts)) (op : Op) :
    Locks N f b (.inr (join op u (read t))::ts) := by
  intro i hi z
  obtain ⟨r,a,v,q⟩ := l i hi z
  exact ⟨r,a,v,q.merge op⟩

theorem Locks.copy (l : Locks N f (b+1) (.inr u::ts)) : Locks N f b (.inr u::.inr u::ts) := by
  intro i hi z
  obtain ⟨r,a,v,q⟩ := l i hi z
  exact ⟨r,a,v,q.copy⟩

theorem Clean.copy (c : Clean N (.inr u::ts)) : Clean N (.inr u::.inr u::ts) :=
  ⟨c.nd,c.bd,fun v hv => c.apart v (by
    change v ∈ u::known ts
    change v ∈ u::u::known ts at hv
    simpa using hv)⟩

theorem Clean.join' (c : Clean N (.inr u::.inr v::ts)) (op : Op) :
    Clean N (.inr (join op u v)::ts) := by
  refine ⟨c.nd,c.bd,?_⟩
  intro w hw
  change w ∈ join op u v :: known ts at hw
  rcases mem_cons.mp hw with rfl|hw
  · intro x y e a
    unfold join
    exact congr (congrArg op (c.apart u mem_cons_self x y e a))
      (c.apart v (mem_cons_of_mem _ mem_cons_self) x y e a)
  exact c.apart w (mem_cons_of_mem _ (mem_cons_of_mem _ hw))

theorem Clean.bit (c : Clean N (.inr u::.inl i::ts)) (op : Op) :
    Clean N (.inr (join op u (raw i))::ts) := by
  have a : (i :: vis ts).Nodup := c.nd
  obtain ⟨out,nd⟩ := nodup_cons.mp a
  refine ⟨nd,fun _ h => c.bd _ (mem_cons_of_mem _ h),?_⟩
  intro w hw x y e eq
  have r (z : Wire) (hz : z ∈ u::known ts) : z x = z y :=
    c.apart z hz x y e (fun _ h => eq _ (fun b => h (mem_cons_of_mem _ b)))
  change w ∈ join op u (raw i) :: known ts at hw
  rcases mem_cons.mp hw with rfl|hw
  · unfold join
    exact congr (congrArg op (r u mem_cons_self)) (eq _ out)
  · exact r _ (mem_cons_of_mem _ hw)

private theorem rest (x y : Point) (_e : x.2=y.2)
    (same : ∀ i ∈ vis ts, raw i x = raw i y)
    (old : ∀ z ∈ known ts, z x = z y) :
    ∀ z ∈ ts.map read, z x = z y := by
  intro z hz
  obtain ⟨a,m,rfl⟩ := mem_map.mp hz
  cases a with
  | inl i => exact same i (mem_filterMap.mpr ⟨_,m,rfl⟩)
  | inr u => exact old u (mem_filterMap.mpr ⟨_,m,rfl⟩)

theorem no_merge (c : Clean N (.inl i::.inl j::ts)) (sep : Separate N f)
    (based : Based f (join g (raw i) (raw j)::ts.map read)) : False := by
  have nd : (i::j::vis ts).Nodup := c.nd
  simp only [nodup_cons,mem_cons,not_or] at nd
  obtain ⟨x,y,e,r,t,v⟩ := sep i (c.bd _ mem_cons_self) j
    (c.bd _ (mem_cons_of_mem _ mem_cons_self)) nd.1.1 g
  apply v
  apply based
  intro a ha
  rcases mem_cons.mp ha with rfl|ha
  · exact t
  apply rest x y e _ _ _ ha
  · intro l hl
    exact r _ (by intro h;subst l;exact nd.1.2 hl) (by intro h;subst l;exact nd.2.1 hl)
  intro z hz
  exact c.apart z hz x y e (fun l notin => r l
    (fun eq => notin (eq.symm ▸ mem_cons_self))
    (fun eq => notin (eq.symm ▸ mem_cons_of_mem _ mem_cons_self)))

theorem xor_only (c : Clean N (.inr u::.inl i::ts))
    (lk : Locks N f b (.inr u::.inl i::ts)) (use : Single N f)
    (run : Recipe f b (join g u (raw i)::ts.map read)) :
    ∃ s, ∀ p q, g p q = (p ^^ q ^^ s) := by
  have hi := c.bd i mem_cons_self
  have no (t : Bool) : g true t ≠ g false t := by
    intro e
    obtain ⟨r,p,v,q⟩ := lk _ hi t
    exact q.no_control v p (fun z => by cases z; rfl; exact e) run
  have both : g false true ≠ g false false := by
    intro eq
    have none : ∀ p q, g p q = g p false := by
      have a := no true
      have b := no false
      rw [eq] at a
      intro p q
      cases p <;> cases q <;> first | rfl | exact eq | exact
        (by decide : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j) _ _ _ a b
    obtain ⟨x,y,h,r,ne⟩ := use i hi
    have known' (z : Wire) (m : z ∈ u::known ts) : z x = z y :=
      c.apart z m x y h (fun l a => r l (fun e => a (e.symm ▸ mem_cons_self)))
    apply ne
    apply run.based
    intro z hz
    rcases mem_cons.mp hz with rfl|hz
    · unfold join
      rw [none,none (u y),known' u mem_cons_self]
    have away := (nodup_cons.mp (show (i :: vis ts).Nodup from c.nd)).1
    exact rest x y h (fun l hl => r l (fun e => away (e ▸ hl))) (fun z m =>
      known' z (mem_cons_of_mem _ m)) _ hz
  refine ⟨g false false,?_⟩
  have truth : ∀ a b c d p q : Bool, a ≠ c → b ≠ d → d ≠ c →
      (if p then (if q then b else a) else (if q then d else c)) = (p ^^ q ^^ c) :=
    by decide +kernel
  intro p q
  have z := truth _ _ _ _ p q (no false) (no true) both
  cases p <;> cases q <;> exact z

end DeltaTriTight
