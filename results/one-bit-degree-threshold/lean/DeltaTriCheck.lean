import DeltaTokens
import DeltaSpec
import DeltaRank

namespace DeltaTriCheck
open Cone DeltaSpec DeltaBase List

abbrev Target := (Nat → Bool) → Bool

def Encodes (C : Circuit) (m i j : Nat) (goal : Target) : Prop :=
  ∀ z w : Nat → Bool, (∀ k < m, k ≠ i → k ≠ j → z k = w k) →
    value C m z = value C m w → goal z = goal w

/- The hidden pair leaves all other coordinates visible. For each choice
   we use a finite list of witnesses, with five rows (x,u,y,v,z) per
   witness. The rows x,y agree on the visible coordinates and give
   different targets, while u,v,z agree on the visible coordinates
   and only z gives a different target. Every encoder separates x,y
   and identifies u,v. Consequently, at any intermediate step at
   least one live signal must separate x,u or y,v.

   A column stores its values on all five lists of rows as consecutive
   blocks of n bits. XOR, AND, and shifts check the witnesses together.
   The kernel checks both their validity and the exhaustive search
   through possible merges with at most the specified number of duplications. -/
private def piece (a b c : Bool) (s t : Nat) : Nat :=
  (if a then s else 0) ^^^ (if b then t else 0) ^^^ (if c then s &&& t else 0)

private def sep (n : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => (t ^^^ (t >>> n)) ||| sep n ts

private def fits (n : Nat) (ts : List Nat) : Bool :=
  let k := sep n ts
  let full := (2^n)-1
  ((k ||| (k >>> (n+n))) &&& full) == full

private def allOps (s t : Nat) (P : Nat → Bool) : Bool :=
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun c =>
    P (piece a b c s t)

private def dead (n : Nat) : Nat → Nat → List Nat → Bool
  | 0,_,ts => !fits n ts
  | d+1,b,ts =>
    !fits n ts || (decide (1 < ts.length) && ts.all fun s =>
      ((b == 0) || dead n d (b-1) (s::ts)) &&
      (ts.erase s).all fun t => decide (s > t) || allOps s t fun z =>
        dead n d b (z :: (ts.erase s).erase t))

private abbrev Sig := Nat → Bool
private def row (cols : List Nat) (x i : Nat) :=
  (cols[i]?.getD 0).testBit x

private def raw (cols : List Nat) (i : Nat) : Sig := fun x => row cols x i

private def agree (m i j : Nat) (x y : Nat → Bool) : Bool :=
  (range m).all fun a => a == i || a == j || x a == y a

private def check (goal : Target) (m i j n : Nat) (cols : List Nat) (t : Nat) : Bool :=
  let x := row cols t
  let u := row cols (n+t)
  let y := row cols (n+n+t)
  let v := row cols (n+(n+n+t))
  let z := row cols (4*n+t)
  agree m i j x y && (goal x != goal y) && agree m i j u v &&
    (goal u == goal v) && agree m i j u z && (goal u != goal z)

private def distinguishes (n : Nat) (F : Sig) :=
  ∀ t < n, F t = F (n+t) → F (n+n+t) = F (n+(n+n+t)) → False

private def essential (m n : Nat) (cols : List Nat) : Bool :=
  (range m).all fun i => (range n).any fun t =>
    agree m i i (row cols t) (row cols (n+t)) &&
    agree m i i (row cols (n+n+t)) (row cols (n+(n+n+t)))

variable {goal : Target} {m : Nat} {F : Sig} {n i j : Nat} {cols : List Nat} {C : Circuit}

private theorem agrees {x y : Nat → Bool} (h : agree m i j x y = true) :
    ∀ a < m, a ≠ i → a ≠ j → x a = y a := by
  intro a ha l r
  simpa [l,r] using all_eq_true.mp h a (mem_range.mpr ha)

private theorem requires (ok : Encodes C m i j goal)
    (test : (range n).all (check goal m i j n cols) = true) :
    distinguishes n (fun x => value C m (row cols x)) := by
  intro t ht a b
  have h := all_eq_true.mp test _ (mem_range.mpr ht)
  simp only [check,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,u⟩,v⟩ := h
  have xy : value C m (row cols t) ≠ value C m (row cols (n+n+t)) :=
    fun e => q (ok _ _ (agrees p) e)
  have uz : value C m (row cols (n+t)) ≠ value C m (row cols (4*n+t)) :=
    fun e => v (ok _ _ (agrees u) e)
  have vz : value C m (row cols (n+(n+n+t))) ≠ value C m (row cols (4*n+t)) :=
    fun e => v (s.trans (ok _ _ (fun l h f g =>
      (agrees r l h f g).symm.trans (agrees u l h f g)) e))
  dsimp only at a b
  rw [a,b] at xy
  exact (by decide +kernel : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False) _ _ _ xy uz vz

private theorem needs (h : distinguishes n F) (e : essential m n cols = true) :
    Needs F (raw cols) m := by
  intro i hi
  obtain ⟨t,ht,a⟩ := any_eq_true.mp (all_eq_true.mp e _ (mem_range.mpr hi))
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
  by_cases eq : F t = F (n+t)
  · exact ⟨_,_,fun a ha ne => agrees v a ha ne ne,h _ (mem_range.mp ht) eq⟩
  · exact ⟨_,_,fun a ha ne => agrees u a ha ne ne,eq⟩

private def Represents (f : Sig) (s : Nat) :=
  ∃ r : Bool, ∀ x, f x = (s.testBit x ^^ r)

private def poly (a b c u v : Bool) :=
  (a && u) ^^ (b && v) ^^ (c && (u && v))

private theorem read_piece (a b c : Bool) (s t i : Nat) :
    (piece a b c s t).testBit i = poly a b c (s.testBit i) (t.testBit i) := by
  cases a <;> cases b <;> cases c <;> simp [piece,poly,Nat.testBit_xor,Nat.testBit_and]

private theorem table (g : Op) (r q : Bool) :
    ∃ a b c : Bool, ∀ u v : Bool,
      g (u ^^ r) (v ^^ q) = (poly a b c u v ^^ g r q) := by
  let f := fun u v => g (u ^^ r) (v ^^ q)
  have t : ∀ k l m n : Bool, ∃ a b c : Bool, ∀ u v : Bool,
      (if u then (if v then n else m) else (if v then l else k)) =
      (poly a b c u v ^^ k) := by decide +kernel
  obtain ⟨a,b,c,w⟩ := t (f false false) (f false true) (f true false) (f true true)
  refine ⟨a,b,c,fun u v => ?_⟩
  have e : f false false = g r q := by simp [f]
  rw [← e]
  change f u v = _
  specialize w u v
  cases u <;> cases v <;> exact w


private theorem merge_rep {f h : Sig} {s t : Nat} (g : Op)
    (u : Represents f s) (v : Represents h t) :
    ∃ a b c : Bool, Represents (join g f h) (piece a b c s t) := by
  obtain ⟨r,p⟩ := u
  obtain ⟨q,l⟩ := v
  obtain ⟨a,b,c,w⟩ := table g r q
  exact ⟨a,b,c,g r q,fun x => by rw [join,p,l,w,read_piece]⟩

private abbrev Item := Sig × Nat
private def Aligned (us : List Item) (fs : List Sig) (ts : List Nat) :=
  us.map Prod.fst = fs ∧ (us.map Prod.snd).Perm ts ∧
    ∀ t ∈ us, Represents t.1 t.2

private theorem same_pair (ts : List Nat) (i : Nat) (h : (sep n ts).testBit i = false) :
    ∀ s ∈ ts, s.testBit i = s.testBit (n+i) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [sep,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight] at h
    have both := (by decide +kernel : ∀ a b c : Bool,
      ((a ^^ b) || c) = false → a = b ∧ c = false) _ _ _ h
    intro s hs
    rcases mem_cons.mp hs with rfl|u
    · exact both.1
    · exact ih both.2 _ u

private theorem feasible {fs : List Sig} {us : List Item} {ts : List Nat}
    (h : distinguishes n F) (based : Based F fs) (matchup : Aligned us fs ts) :
    fits n ts = true := by
  obtain ⟨eq,perm,rep⟩ := matchup
  rw [← eq] at based
  have force (t : Nat) (ht : (sep n ts).testBit t = false) : F t = F (n+t) := by
    apply based
    intro f hf
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hf
    obtain ⟨r,g⟩ := rep u hu
    have same := same_pair ts t ht u.2 (perm.mem_iff.mp (mem_map_of_mem hu))
    rw [g,g,same]
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · cases a : (sep n ts).testBit i <;> cases b : (sep n ts).testBit (n+n+i)
    · exact False.elim (h i hi (force i a) (force _ b))
    all_goals rfl
  · simp [hi]

private theorem each {P : Nat → Bool} {s t : Nat} (pass : allOps s t P = true)
    (a b c : Bool) : P (piece a b c s t) = true := by
  have mem (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  exact all_eq_true.mp (all_eq_true.mp (all_eq_true.mp pass a (mem a)) b (mem b)) c (mem c)

private theorem impossible {b d k : Nat} {fs : List Sig} {us : List Item} {ts : List Nat}
    (h : distinguishes n F) (use : Recipe F b fs) (le : b ≤ k) 
    (matchup : Aligned us fs ts) (cert : dead n d k ts = true) : False := by
  induction use generalizing d k us ts with
  | terminal out =>
    have yes := feasible h out matchup
    have length := matchup.2.1.length_eq
    have e := congrArg List.length matchup.1
    rw [length_map] at e length
    have l : ts.length = 1 := length.symm.trans e
    cases d <;> simp [dead,yes,l] at cert
  | @merge b g f r fs use ih =>
    have yes := feasible h (Recipe.merge use).based matchup
    cases d with
    | zero => simp [dead,yes] at cert
    | succ d =>
      simp only [dead,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
      obtain ⟨eq,p,rep⟩ := matchup
      obtain ⟨u,xs,rfl,rfl,e⟩ := map_eq_cons_iff.mp eq
      obtain ⟨v,ys,rfl,rfl,eq'⟩ := map_eq_cons_iff.mp e
      rw [map_cons,map_cons] at p
      obtain ⟨hu,pu⟩ := cons_perm_iff_perm_erase.mp p
      obtain ⟨hv,pv⟩ := cons_perm_iff_perm_erase.mp pu
      obtain ⟨a,b',c,ok⟩ := merge_rep g (rep u mem_cons_self)
        (rep v (mem_cons_of_mem _ mem_cons_self))
      let t := (join g u.1 v.1,piece a b' c u.2 v.2)
      have next : dead n d k (t.2 :: (ts.erase u.2).erase v.2) = true := by
        by_cases lt : u.2 > v.2
        · have swapped : (v.2 :: u.2 :: ys.map Prod.snd).Perm ts :=
            (Perm.swap _ _ _).trans p
          obtain ⟨l,rest⟩ := cons_perm_iff_perm_erase.mp swapped
          have r := rest.mem_iff.mp mem_cons_self
          have br := all_eq_true.mp (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 v.2 l)).2 _ r
          rw [show decide (v.2 > u.2) = false by simp; omega,Bool.false_or] at br
          have flip : t.2 = piece b' a c v.2 u.2 := by
            change piece a b' c u.2 v.2 = _
            rw [piece,piece,Nat.and_comm u.2 v.2,Nat.xor_comm (if a then u.2 else 0)]
          rw [flip,erase_comm]
          exact each br b' a c
        · have br := all_eq_true.mp (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 u.2 hu)).2 v.2 hv
          rw [show decide (u.2 > v.2) = false by simp [lt],Bool.false_or] at br
          exact each br a b' c
      apply ih le (us:=t :: ys) _ next
      refine ⟨by rw [map_cons,eq'],pv.cons _,?_⟩
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact ok
      · exact rep z (mem_cons_of_mem _ (mem_cons_of_mem _ hz))
  | @duplicate b f fs use ih =>
    have yes := feasible h (Recipe.duplicate use).based matchup
    cases d with
    | zero => simp [dead,yes] at cert
    | succ d =>
      simp only [dead,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
      obtain ⟨eq,p,rep⟩ := matchup
      obtain ⟨u,xs,rfl,rfl,e⟩ := map_eq_cons_iff.mp eq
      have hu : u.2 ∈ ts := p.mem_iff.mp (mem_map_of_mem mem_cons_self)
      have more := (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 u.2 hu)).1
      rw [show (k == 0) = false by simp;omega, Bool.false_or] at more
      have chk : dead n d (k-1) (u.2::ts) = true := more
      apply ih (by omega) (us:=u::u::xs) _ chk
      refine ⟨by rw [map_cons,map_cons,e],p.cons _,?_⟩
      intro z hz
      exact rep z (by simpa using hz)
  | perm s _ ih =>
    obtain ⟨eq,p,rep⟩ := matchup
    obtain ⟨vs,e,q⟩ := DeltaTokens.lift_perm s eq
    exact ih le ⟨e,(q.map Prod.snd).symm.trans p,
      fun t ht => rep t (q.mem_iff.mpr ht)⟩ cert

private def seed (m : Nat) (cs : List Nat) : List Item :=
  (range m).map fun i => (raw cs i,cs[i]?.getD 0)

private theorem rep (i : Nat) : Represents (raw cols i) (cols[i]?.getD 0) :=
  ⟨false,fun _ => (Bool.xor_false _).symm⟩

private theorem initial (len : cols.length = m) :
    Aligned (seed m cols) ((range m).map (raw cols)) cols := by
  have eq : (seed m cols).map Prod.snd = cols := by
    apply List.ext_getElem (by simp [seed,len])
    intro i hi hj
    simp [seed,hj]
  refine ⟨by rw [seed,map_map]; rfl,by rw [eq],?_⟩
  intro t ht
  obtain ⟨k,_,rfl⟩ := mem_map.mp ht
  exact rep k


private theorem excess {fs xs : List Sig} {ts : List Nat} {us : List Item}
    {b d k : Nat} (h : distinguishes n F) (use : Recipe F b (xs ++ fs))
    (le : b + xs.length ≤ k)
    (ok : ∀ f ∈ xs, f ∈ fs ∨ ∃ c : Bool, f = fun _ => c)
    (matchup : Aligned us fs ts)
    (test : ∀ i ≤ k, dead n d (k-i) (replicate i 0 ++ ts) = true) : False := by
  induction xs generalizing b fs ts us k with
  | nil =>
    simp only [nil_append] at use
    exact impossible h use (k:=k) (d:=d) (by simp_all only [length_nil,Nat.add_zero])
      matchup (by simpa using test 0 (Nat.zero_le _))
  | cons f xs ih =>
    rw [length_cons] at le
    rw [cons_append] at use
    rcases ok f mem_cons_self with inFs|⟨c,rfl⟩
    · have mem : f ∈ xs ++ fs := mem_append_right _ inFs
      classical
      have p := perm_cons_erase mem
      have r := Recipe.perm (p.symm.cons f) use
      have z := Recipe.perm p (Recipe.duplicate r)
      exact ih z (by omega) (fun g hg => ok g (by simp [hg])) matchup test
    · have r := Recipe.perm (perm_middle (l₁:=xs)) use
      have al : Aligned (((fun _ => c),0)::us) ((fun _ => c)::fs) (0::ts) := by
        refine ⟨by rw [map_cons,matchup.1],matchup.2.1.cons _,?_⟩
        intro t ht
        rcases mem_cons.mp ht with rfl|ht
        · exact ⟨c,fun _ => by simp⟩
        · exact matchup.2.2 t ht
      apply ih (k:=k-1) r (by omega) _ al
      · intro i hi
        have := test (i+1) (by omega)
        rw [show k-(i+1)=k-1-i by omega,replicate_succ'] at this
        simpa [append_assoc] using this
      · intro g hg
        exact (ok g (by simp [hg])).imp_left (mem_cons_of_mem _)

def Certificate (goal : Target) (m i j n d k : Nat) (cols : List Nat) :=
  cols.length = m ∧ (range n).all (check goal m i j n cols) = true ∧
  essential m n cols = true ∧
  (range (k+1)).all (fun r => dead n d (k-r) (replicate r 0 ++ cols)) = true

theorem estimate {d k : Nat} (ok : Encodes C m i j goal)
    (cert : Certificate goal m i j n d k cols) : m+k ≤ C.gates.length := by
  obtain ⟨len,valid,essen,test⟩ := cert
  have h := requires ok valid
  let inp := fun x => DeltaRank.word m (row cols x)
  have allowed (i : Nat) : Allowed (raw cols) m (fun x => (inp x)[i]?.getD false) := by
    by_cases hi : i < m
    · exact .inl ⟨i,hi,funext fun x => by simp [inp,DeltaRank.raw,hi,raw]⟩
    · exact .inr ⟨false,funext fun x => by simp [inp,DeltaRank.raw,hi]⟩
  obtain ⟨b,xs,cap,le,use⟩ := start C inp (raw cols) m allowed (fun _ => rfl) (needs h essen)
  apply Nat.le_of_not_gt
  intro lt
  apply excess h (Recipe.perm perm_append_comm use) (k:=k) (d:=d) (by omega) _ (initial len)
  · intro i hi
    exact all_eq_true.mp test i (mem_range.mpr (by omega))
  · intro f hf
    rcases le f hf with ⟨i,hi,rfl⟩|u
    · exact Or.inl (mem_map_of_mem (mem_range.mpr hi))
    · exact Or.inr u



def checkRows (goal : Target) (m i j n d k : Nat) (cols : List Nat) : Bool :=
  cols.length == m && (range n).all (check goal m i j n cols) &&
  essential m n cols &&
  (range (k+1)).all (fun r => dead n d (k-r) (replicate r 0 ++ cols))

theorem rows_sound {d k : Nat} (ok : checkRows goal m i j n d k cols = true) :
    Certificate goal m i j n d k cols := by
  simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

end DeltaTriCheck
