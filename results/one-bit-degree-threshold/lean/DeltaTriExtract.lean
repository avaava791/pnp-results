import DeltaTriClean

/- On a slice, the marked live wires follow precisely the five allowed
   operations. The duplication budget does not increase. -/
namespace DeltaTriTight
open List DeltaBase DeltaTriPrune
open DeltaTriPath (source other)
abbrev proj (r : Point → Point) (u : Wire) : DeltaTriPath.Signal :=
  fun x s t => u (r (x,s,t))
abbrev marks (r : Point → Point) (ts : List Tag) := (known ts).map (proj r)
abbrev slots (L : Nat) (ts : List Tag) := (vis ts).filter (fun i => decide (i<L))

structure Slice (r : Point → Point) (L N : Nat) : Prop where
  first : proj r h = source
  second : proj r k = other
  live : ∀ i < L, proj r (raw i) = fun x _ _ => x i
  fixed : ∀ i < N, L ≤ i → ∃ c, proj r (raw i) = fun _ _ _ => c

def Hidden (f : Wire) := ∃ x y : Point, x.1 = y.1 ∧ f x ≠ f y
def Extract (r : Point → Point) (L : Nat) (f : Wire) (b : Nat) (ts : List Tag) :=
  ∃ d ≤ b, DeltaTriJoin.Recipe (proj r f) (marks r ts) (slots L ts) d

variable {r : Point → Point} {L N b i : Nat} {ts : List Tag} {f u : Wire} {g : Op}

private theorem consume (sl : Slice r L N) (use : Single N f)
    (c : Clean N (.inr u::.inl i::ts)) (lk : Locks N f b (.inr u::.inl i::ts))
    (run : Recipe f b (join g u (raw i)::ts.map read))
    (ih : Clean N (.inr (join g u (raw i))::ts) →
        Locks N f b (.inr (join g u (raw i))::ts) →
        Extract r L f b (.inr (join g u (raw i))::ts)) :
    Extract r L f b (.inr u::.inl i::ts) := by
  obtain ⟨s,e⟩ := xor_only c lk use run
  obtain ⟨d,le,next⟩ := ih (c.bit g) (lk.merge g)
  change DeltaTriJoin.Recipe _ (proj r (join g u (raw i)) :: marks r ts) (slots L ts) d at next
  refine ⟨d,le,?_⟩
  change DeltaTriJoin.Recipe _ (proj r u::marks r ts)
    (filter (fun j => decide (j<L)) (i::vis ts)) _
  rw [filter_cons]
  have eq : proj r (join g u (raw i)) =
      fun x a z => proj r u x a z ^^ proj r (raw i) x a z ^^ s := by
    funext x a z; exact e _ _
  rw [eq] at next
  by_cases lt : i < L
  · simp only [lt,decide_true,ite_true]
    rw [sl.live i lt] at next
    exact .bit s next
  · simp only [lt,decide_false,Bool.false_eq_true,ite_false]
    obtain ⟨w,ew⟩ := sl.fixed i (c.bd _ mem_cons_self) (by omega)
    rw [ew] at next
    simp only [Bool.xor_assoc] at next
    exact .sign (w ^^ s) next

private theorem polarity (use : Based f [u]) (hid : Hidden f) :
    ∃ c, ∀ x, f x = (u x ^^ c) := by
  obtain ⟨x,y,_,ne⟩ := hid
  have a (z w : Point) (e : u z = u w) : f z = f w :=
    use _ _ (fun _ h => (mem_singleton.mp h).symm ▸ e)
  have d : u x ≠ u y := fun e => ne (a x y e)
  refine ⟨u x ^^ f x,fun z => ?_⟩
  have fin : ∀ l m n s t v : Bool, l ≠ m → s ≠ t → (n=l → v=s) → (n=m → v=t) →
      v = (n ^^ (l ^^ s)) := by decide +kernel
  exact fin _ _ _ _ _ _ d ne (a z x) (a z y)

private theorem extract_aux {xs : List Wire} (sl : Slice r L N) (room : 2 ≤ N)
    (sep : Separate N f) (hid : Hidden f) (run : Recipe f b xs) (eq : ts.map read = xs)
    (c : Clean N ts) (lk : Locks N f b ts) : Extract r L f b ts := by
  induction run generalizing ts with
  | terminal use =>
    obtain ⟨t,rfl,e⟩ := map_eq_singleton_iff.mp eq
    subst_vars
    cases t with
    | inl i =>
      obtain ⟨x,y,p,n⟩ := hid
      exact False.elim (n (use _ _ (fun z hz => by
        rw [mem_singleton.mp hz];exact congrFun p i)))
    | inr u =>
      obtain ⟨s,a⟩ := polarity use hid
      refine ⟨0,Nat.zero_le _,.sign s ?_⟩
      have z : (fun x l t => proj r u x l t ^^ s) = proj r f := by
        funext x l t; exact (a _).symm
      rw [z];exact .done
  | perm p _ ih =>
    obtain ⟨ys,q,w⟩ := DeltaTokens.lift_perm p eq
    obtain ⟨d,le,a⟩ := ih q (c.perm w) (lk.perm w)
    exact ⟨_,le,.perm ((w.filterMap _).map _) ((w.filterMap _).filter _) a⟩
  | @duplicate b u rest run ih =>
    obtain ⟨t,ys,rfl,e,ey⟩ := map_eq_cons_iff.mp eq
    subst u;subst rest
    cases t with
    | inl i =>
      obtain ⟨r,p,v,q⟩ := lk i (c.bd i mem_cons_self) false
      exact False.elim (q.no_copy v ⟨_,p⟩ run)
    | inr u =>
      obtain ⟨d,le,a⟩ := ih (ts:=.inr u::.inr u::ys) rfl c.copy lk.copy
      exact ⟨d+1,by omega,.copy a⟩
  | @merge b g u v rest run ih =>
    obtain ⟨s,ys,rfl,e,ey⟩ := map_eq_cons_iff.mp eq
    obtain ⟨t,ws,rfl,e',ew⟩ := map_eq_cons_iff.mp ey
    subst u;subst v;subst rest
    cases s <;> cases t with
    | inl j =>
      first
      | exact False.elim (no_merge (g:=g) c sep run.based)
      | exact consume (g:=g) sl (sep.single room) c lk run (ih rfl)
    | inr v =>
      first
      | exact consume (g:=fun a b => g b a) sl (sep.single room) (c.perm (.swap _ _ _)) (lk.perm (.swap _ _ _))
          run (ih rfl)
      | obtain ⟨d,le,a⟩ := ih (ts:=.inr (join g _ v)::ws) rfl (c.join' g) (lk.merge g)
        exact ⟨_,le,.join g a⟩

theorem extract (sl : Slice r L N) (room : 2 ≤ N) (sep : Separate N f) (hid : Hidden f)
    (run : Recipe f b (start N)) (lk : Locks N f b (input N)) :
    ∃ d ≤ b, ∃ is : List Nat, is.Nodup ∧
        DeltaTriJoin.Recipe (proj r f) [source,other] is d := by
  obtain ⟨d,le,z⟩ := extract_aux sl room sep hid run (read_input N) (input_clean _) lk
  unfold marks at z
  rw [input_known,map_cons,map_cons,sl.first,sl.second] at z
  exact ⟨d,le,_,(input_clean N).nd.filter _,z⟩

end DeltaTriTight
