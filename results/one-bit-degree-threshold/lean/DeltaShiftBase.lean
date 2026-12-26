import DeltaTriShift

/- A certificate for a two-duplication search. Each table leaf is a
   multiset of live columns. The stamp merely routes a query down the
   binary tree. Every successful lookup checks an actual permutation,
   so no injectivity or ordering property of the stamp is assumed. -/
namespace DeltaShift
open Cone DeltaSpec DeltaBase DeltaTriCheck List

inductive Table where
  | empty
  | leaf (row : List Nat)
  | branch (pivot : Nat) (left right : Table)

def Table.lookup (key : Nat) (row : List Nat) : Table → Bool
  | .empty => false
  | .leaf x => row.isPerm x
  | .branch k l r => if key < k then lookup key row l else lookup key row r

def Table.every (P : List Nat → Bool) : Table → Bool
  | .empty => true
  | .leaf x => P x
  | .branch _ l r => every P l && every P r

def stamp : List Nat → Nat
  | [] => 0
  | x :: xs => let v := x % 0x100000001b3
               v*v + stamp xs

def Table.seen (T : Table) (xs : List Nat) := T.lookup (stamp xs) xs

private def piece (a b c : Bool) (s t : Nat) : Nat :=
  (if a then s else 0) ^^^ (if b then t else 0) ^^^ (if c then s &&& t else 0)

private def sep (n t : Nat) : Nat :=
  let u := t ^^^ (t >>> n)
  u ||| (u >>> (2*n))

private def cover (n : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => sep n t ||| cover n ts

private def fits (n t : Nat) : Bool := (t &&& (2^n-1)) == (2^n-1)

private def allOps (s t : Nat) (P : Nat → Bool) : Bool :=
  P 0 && P s && P t && P (s ^^^ t) && P (s &&& t) &&
    P (s ^^^ (s &&& t)) && P (t ^^^ (s &&& t)) && P ((s ^^^ t) ^^^ (s &&& t))

/-- Each duplication must be listed in D. Every merge either loses
    a required distinction immediately or belongs to M. -/
def step (n b : Nat) (D M : Table) (ts : List Nat) : Bool :=
  decide (1 < ts.length) && ts.all fun s =>
    ((b == 0) || D.seen (s :: ts)) &&
    (ts.erase s).all fun t =>
      decide (s>t) ||
        let rest := (ts.erase s).erase t
        let r := cover n rest
        allOps s t fun u => !(fits n (r ||| sep n u)) || M.seen (u :: rest)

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

private theorem same_pair (ts : List Nat) (i : Nat) (h : (cover n ts).testBit i = false) :
    ∀ s ∈ ts, s.testBit i = s.testBit (n+i) ∧
       s.testBit (n+n+i) = s.testBit (n+(n+n+i)) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [cover, Nat.testBit_or, Bool.or_eq_false_iff] at h
    intro s hs
    rcases mem_cons.mp hs with rfl|u
    · have a := h.1
      simp only [sep,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
        Nat.two_mul,Bool.or_eq_false_iff] at a
      have eq : ∀ x y : Bool, (x ^^ y) = false → x = y := by decide +kernel
      exact ⟨eq _ _ a.1,eq _ _ a.2⟩
    · exact ih h.2 _ u

private theorem feasible {fs : List Sig} {us : List Item} {ts : List Nat}
    (h : distinguishes n F) (based : Based F fs) (matchup : Aligned us fs ts) :
    fits n (cover n ts) = true := by
  obtain ⟨eq,perm,rep⟩ := matchup
  rw [← eq] at based
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · cases t : (cover n ts).testBit i
    · exfalso
      apply h i hi
      · apply based
        intro f hf
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hf
        obtain ⟨r,g⟩ := rep u hu
        have same := same_pair ts i t u.2 (perm.mem_iff.mp (mem_map_of_mem hu))
        rw [g,g,same.1]
      · apply based
        intro f hf
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hf
        obtain ⟨r,g⟩ := rep u hu
        have same := same_pair ts i t u.2 (perm.mem_iff.mp (mem_map_of_mem hu))
        rw [g,g,same.2]
    · rfl
  · simp [hi]

private theorem each {P : Nat → Bool} {s t : Nat} (pass : allOps s t P = true)
    (a b c : Bool) : P (piece a b c s t) = true := by
  simp only [allOps,Bool.and_eq_true] at pass
  cases a <;> cases b <;> cases c <;>
    simp only [piece,ite_true,Bool.false_eq_true,ite_false,Nat.xor_zero,Nat.zero_xor] <;> grind

private def Reject (n k : Nat) (ts : List Nat) :=
  ∀ {b : Nat} {F : Sig} {fs : List Sig} {us : List Item},
    distinguishes n F → Recipe F b fs → b ≤ k → Aligned us fs ts → False

def Valid (n b : Nat) (T : Table) :=
  ∀ key xs, T.lookup key xs = true → Reject n b xs

variable {b k : Nat} {D M T : Table}

theorem empty : Valid n k .empty := by
  intro key xs h
  contradiction

theorem branch {a d : Table} {p : Nat} (ha : Valid n k a) (hd : Valid n k d) :
    Valid n k (.branch p a d) := by
  intro key xs h
  rw [Table.lookup] at h
  split at h
  · exact ha key xs h
  · exact hd key xs h

private theorem reject (copies : Valid n (k-1) D) (merges : Valid n k M) {ts : List Nat}
    (cert : step n k D M ts = true) : Reject n k ts := by
  intro b F fs us h use le matchup
  induction use generalizing us with
  | terminal out =>
    have length := matchup.2.1.length_eq
    have e := congrArg List.length matchup.1
    rw [length_map] at e length
    have l : ts.length = 1 := length.symm.trans e
    simp [step,l] at cert
  | @merge b g f r fs use ih =>
    simp only [step,Bool.and_eq_true] at cert
    obtain ⟨eq,p,rep⟩ := matchup
    obtain ⟨u,xs,rfl,rfl,e⟩ := map_eq_cons_iff.mp eq
    obtain ⟨v,ys,rfl,rfl,eq'⟩ := map_eq_cons_iff.mp e
    rw [map_cons,map_cons] at p
    obtain ⟨hu,pu⟩ := cons_perm_iff_perm_erase.mp p
    obtain ⟨hv,pv⟩ := cons_perm_iff_perm_erase.mp pu
    obtain ⟨a,b',c,ok⟩ := merge_rep g (rep u mem_cons_self)
      (rep v (mem_cons_of_mem _ mem_cons_self))
    let t := (join g u.1 v.1,piece a b' c u.2 v.2)
    let rest := (ts.erase u.2).erase v.2
    have next : (!(fits n (cover n rest ||| sep n t.2)) || M.seen (t.2 :: rest)) = true := by
      by_cases lt : u.2 > v.2
      · have swapped : (v.2 :: u.2 :: ys.map Prod.snd).Perm ts :=
          (Perm.swap _ _ _).trans p
        obtain ⟨l,rest'⟩ := cons_perm_iff_perm_erase.mp swapped
        have r := rest'.mem_iff.mp mem_cons_self
        have br := all_eq_true.mp (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 v.2 l)).2 _ r
        rw [show decide (v.2 > u.2) = false by simp; omega,Bool.false_or] at br
        have flip : t.2 = piece b' a c v.2 u.2 := by
          change piece a b' c u.2 v.2 = _
          rw [piece,piece,Nat.and_comm u.2 v.2,Nat.xor_comm (if a then u.2 else 0)]
        unfold rest
        rw [flip,erase_comm]
        exact each br b' a c
      · have br := all_eq_true.mp (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 u.2 hu)).2 v.2 hv
        rw [show decide (u.2 > v.2) = false by simp [lt],Bool.false_or] at br
        exact each br a b' c
    have align : Aligned (t :: ys) (join g u.1 v.1 :: fs) (t.2 :: rest) := by
      refine ⟨by rw [map_cons,eq'],pv.cons _,?_⟩
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact ok
      · exact rep z (mem_cons_of_mem _ (mem_cons_of_mem _ hz))
    have yes := feasible h use.based align
    rw [cover,Nat.or_comm] at yes
    rw [yes,Bool.not_true,Bool.false_or] at next
    exact merges _ _ next h use le align
  | @duplicate b f fs use ih =>
    simp only [step,Bool.and_eq_true] at cert
    obtain ⟨eq,p,rep⟩ := matchup
    obtain ⟨u,xs,rfl,rfl,e⟩ := map_eq_cons_iff.mp eq
    have hu : u.2 ∈ ts := p.mem_iff.mp (mem_map_of_mem mem_cons_self)
    have more := (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 u.2 hu)).1
    rw [show (k == 0) = false by simp;omega, Bool.false_or] at more
    apply copies _ _ more h use (by omega) (us:=u::u::xs)
    exact ⟨by rw [map_cons,map_cons,e],p.cons _,fun t ht => rep t (by simpa using ht)⟩
  | perm s _ ih =>
    obtain ⟨eq,p,rep⟩ := matchup
    obtain ⟨vs,e,q⟩ := DeltaTokens.lift_perm s eq
    exact ih le ⟨e,(q.map Prod.snd).symm.trans p,
      fun t ht => rep t (q.mem_iff.mpr ht)⟩

theorem checked (copies : Valid n (k-1) D) (merges : Valid n k M)
    (pass : T.every (step n k D M) = true) : Valid n k T := by
  induction T with
  | empty => exact empty
  | leaf row =>
    intro key xs h b F fs us target use le align
    have p : xs.Perm row := isPerm_iff.mp h
    exact reject copies merges (ts:=row) pass target use le
      ⟨align.1,align.2.1.trans p,align.2.2⟩
  | branch pivot a d ia id =>
    rw [Table.every,Bool.and_eq_true] at pass
    exact branch (ia pass.1) (id pass.2)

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
    {b k : Nat} (h : distinguishes n F) (use : Recipe F b (xs ++ fs))
    (le : b + xs.length ≤ k)
    (ok : ∀ f ∈ xs, f ∈ fs ∨ ∃ c : Bool, f = fun _ => c)
    (matchup : Aligned us fs ts)
    (test : ∀ i ≤ k, Reject n (k-i) (replicate i 0 ++ ts)) : False := by
  induction xs generalizing b fs ts us k with
  | nil =>
    simp only [nil_append] at use
    exact test 0 (Nat.zero_le _) h use (by simpa using le) matchup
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
        have this : Reject n (k-(i+1)) (replicate (i+1) 0 ++ ts) := test (i+1) (by omega)
        rw [show k-(i+1)=k-1-i by omega,replicate_succ'] at this
        rw [append_assoc,singleton_append] at this
        exact @this
      · intro g hg
        exact (ok g (by simp [hg])).imp_left (mem_cons_of_mem _)

def Base (goal : Target) (m i j n : Nat) (cols : List Nat) (T₀ T₁ T₂ : Table) : Bool :=
  cols.length == m && (range n).all (check goal m i j n cols) && essential m n cols &&
  T₀.seen cols && T₁.seen (0::cols) && T₂.seen (0::0::cols)

theorem lower {T₀ T₁ T₂ : Table}
    (ok : Encodes C m i j goal)
    (r₀ : Valid n 2 T₀) (r₁ : Valid n 1 T₁) (r₂ : Valid n 0 T₂)
    (cert : Base goal m i j n cols T₀ T₁ T₂ = true) : m+2 ≤ C.gates.length := by
  simp only [Base,Bool.and_eq_true,beq_iff_eq] at cert
  obtain ⟨⟨⟨⟨⟨len,valid⟩,essen⟩,t₀⟩,t₁⟩,t₂⟩ := cert
  have h := requires ok valid
  let inp := fun x => DeltaRank.word m (row cols x)
  have allowed (i : Nat) : Allowed (raw cols) m (fun x => (inp x)[i]?.getD false) := by
    by_cases hi : i < m
    · exact .inl ⟨i,hi,funext fun x => by simp [inp,DeltaRank.raw,hi,raw]⟩
    · exact .inr ⟨false,funext fun x => by simp [inp,DeltaRank.raw,hi]⟩
  obtain ⟨b,xs,cap,le,use⟩ := start C inp (raw cols) m allowed (fun _ => rfl) (needs h essen)
  apply Nat.le_of_not_gt
  intro lt
  apply excess h (Recipe.perm perm_append_comm use) (k:=2) (by omega) _ (initial len)
  · intro i hi
    obtain rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    · exact r₀ _ _ t₀
    · exact r₁ _ _ t₁
    · exact r₂ _ _ t₂
  · intro f hf
    rcases le f hf with ⟨i,hi,rfl⟩|u
    · exact Or.inl (mem_map_of_mem (mem_range.mpr hi))
    · exact Or.inr u

end DeltaShift
