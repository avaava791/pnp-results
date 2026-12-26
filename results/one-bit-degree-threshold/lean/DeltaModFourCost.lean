import DeltaModFour

/- A self-contained, non-sharp ordinary size lower bound for residue tests.
   Keep active coordinates until their first copy and then freeze them to
   zero. As long as five remain, no gate can merge two active coordinates. -/
namespace DeltaModFour
open List HalfFamily Cone DeltaBase DeltaRecipe DeltaCone TailMin

private abbrev V := Nat → Bool
private abbrev W := Signal V
private abbrev Tag := W × List Nat
private abbrev active (ts : List Tag) := ts.flatMap Prod.snd
private def raw (i : Nat) (x : V) := x i
private def value (r : Nat) (s : Bool) (L : List Nat) (x : V) := test r s (L.map x)
private def Known (Y : V → V) (t : Tag) : Prop :=
  t.2.length ≤ 1 ∧ ∀ x y : V, (∀ i ∈ t.2, x i = y i) → t.1 (Y x) = t.1 (Y y)

variable {r N n i j b : Nat} {s : Bool} {L : List Nat} {Y : V → V} {F : W}
  {ts : List Tag} {u v : Tag}

private theorem pick (nd : L.Nodup) (le : n ≤ L.length) :
    ∃ x : V, (L.map x).count true = n := by
  let x := fun i => decide (i ∈ L.take n)
  refine ⟨x,?_⟩
  have d := nd
  rw [← take_append_drop n L,nodup_append] at d
  have a : (L.take n).map x = replicate (L.take n).length true :=
    map_eq_replicate_iff.mpr (fun _ h => decide_eq_true h)
  have k : (L.drop n).map x = replicate (L.drop n).length false :=
    map_eq_replicate_iff.mpr (fun i h => decide_eq_false (fun h' => d.2.2 i h' i h rfl))
  rw [← take_append_drop n L,map_append,a,k,count_append,count_replicate,count_replicate,
    length_take_of_le le]
  simp

private def put (i : Nat) (a : Bool) (x : V) : V := fun k => if k=i then a else x k

private theorem put_out {k : Nat} (a : Bool) (x : V) (h : k ≠ i) : put i a x k = x k :=
  ite_eq_right h

private theorem full (r N : Nat) (s : Bool) (large : 4 ≤ N) :
    Needs (value r s (range N)) raw N := by
  intro i hi
  have p := perm_cons_erase (mem_range.mpr hi)
  obtain ⟨out,nd⟩ := nodup_cons.mp (p.nodup_iff.mp nodup_range)
  have l := p.length_eq
  rw [length_range,length_cons] at l
  obtain ⟨x,hx⟩ := pick nd (n:=r%4) (by omega)
  have eq (a : Bool) :
      ((range N).map (put i a x)).count true = (a::((range N).erase i).map x).count true := by
    rw [(p.map _).count_eq,map_cons]
    have h : ((range N).erase i).map (put i a x) = ((range N).erase i).map x :=
      map_congr_left fun k hk => put_out _ _ (fun e => out (e ▸ hk))
    simp [h,put]
  refine ⟨put i false x,put i true x,fun j _ ne =>
    (put_out _ _ ne).trans (put_out _ _ ne).symm,?_⟩
  simp only [value,test,eq,count_cons,hx]
  cases s <;> simp <;> omega

private theorem forbid {g : Op}
    (nd : (i::j::active ts).Nodup) (many : 3 ≤ (active ts).length)
    (hu : u.2=[i]) (hv : v.2=[j])
    (ku : Known Y u) (kv : Known Y v) (ko : ∀ t ∈ ts, Known Y t)
    (eq : ∀ x, F (Y x) = value r s (i::j::active ts) x)
    (based : Based F (join g u.1 v.1 :: ts.map Prod.fst)) : False := by
  obtain ⟨a,nd⟩ := nodup_cons.mp nd
  obtain ⟨z,nd⟩ := nodup_cons.mp nd
  have ij : i ≠ j := by intro e; exact a (by rw [e];exact mem_cons_self)
  let row (b c : Bool) (x : V) := put i b (put j c x)
  have ri (b c : Bool) (x : V) : row b c x i = b := by simp [row,put]
  have rj (b c : Bool) (x : V) : row b c x j = c := by simp [row,put,Ne.symm ij]
  have off (b c : Bool) (x : V) (k : Nat) (hk : k ∈ active ts) : row b c x k = x k := by
    have ki : k ≠ i := fun e => a (mem_cons_of_mem _ (e ▸ hk))
    have kj : k ≠ j := fun e => z (e ▸ hk)
    simp [row,put,ki,kj]
  let code (b c : Bool) := join g u.1 v.1 (Y (row b c (fun _ => false)))
  have fixed (b c : Bool) (x : V) : join g u.1 v.1 (Y (row b c x)) = code b c := by
    have h := ku.2 (row b c x) (row b c (fun _ => false))
      (fun t ht => by rw [hu] at ht;rw [mem_singleton.mp ht,ri,ri])
    have q := kv.2 (row b c x) (row b c (fun _ => false))
      (fun t ht => by rw [hv] at ht;rw [mem_singleton.mp ht,rj,rj])
    simp only [code,join,h,q]
  have check (b c d e : Bool) (pair : code b c = code d e)
      (ns : b.toNat + c.toNat ≠ d.toNat + e.toNat) : False := by
    let w := (r+4-(b.toNat+c.toNat))%4
    obtain ⟨x,hx⟩ := pick nd (n:=w) (by unfold w;omega)
    have cmp : F (Y (row b c x)) = F (Y (row d e x)) := by
      apply based
      intro f hf
      rcases mem_cons.mp hf with rfl|h
      · rw [fixed,fixed,pair]
      obtain ⟨t,ht,rfl⟩ := mem_map.mp h
      apply (ko _ ht).2
      intro k hk
      have m : k ∈ active ts := mem_flatMap.mpr ⟨t,ht,hk⟩
      rw [off _ _ _ _ m,off _ _ _ _ m]
    have score (b c : Bool) :
        ((i::j::active ts).map (row b c x)).count true = w + c.toNat + b.toNat := by
      have h : (active ts).map (row b c x) = (active ts).map x :=
        map_congr_left (off _ _ _)
      rw [map_cons,map_cons,ri,rj,h,count_cons,count_cons,hx]
      cases b <;> cases c <;> rfl
    rw [eq,eq,value,value,test,test,score,score,Bool.xor_left_inj] at cmp
    have t := Bool.eq_iff_iff.mp cmp
    simp only [decide_eq_true_eq,w] at t
    have le (m : Bool) : m.toNat ≤ 1 := by cases m <;> decide
    have q := le b
    have z := le c
    have u := le d
    have v := le e
    omega
  have three : ∀ a b c : Bool, a=b ∨ a=c ∨ b=c := by decide +kernel
  rcases three (code false false) (code true false) (code true true) with h|h|h
  · exact check _ _ _ _ h (by decide)
  · exact check _ _ _ _ h (by decide)
  · exact check _ _ _ _ h (by decide)

private theorem track {fs : List W} (trace : Recipe F b fs)
    (form : ts.map Prod.fst = fs) (nd : (active ts).Nodup)
    (ko : ∀ t ∈ ts, Known Y t) (eq : ∀ x, F (Y x) = value r s (active ts) x) :
    (active ts).length ≤ b+4 := by
  induction trace generalizing ts Y with
  | terminal =>
    obtain ⟨t,rfl,_⟩ := map_eq_singleton_iff.mp form
    have l := (ko t mem_cons_self).1
    simp only [active,flatMap_cons,flatMap_nil,append_nil]; omega
  | @merge b g _ _ _ tr ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp form
    obtain ⟨v,vs,rfl,rfl,ev⟩ := map_eq_cons_iff.mp eu
    have a := ko u mem_cons_self
    have c := ko v (mem_cons_of_mem _ mem_cons_self)
    have tail (t) (h : t ∈ vs) := ko t (mem_cons_of_mem _ (mem_cons_of_mem _ h))
    let q : Tag := (join g u.1 v.1,u.2 ++ v.2)
    have ap : active (q::vs) = active (u::v::vs) := by
      simp only [active,q,flatMap_cons,append_assoc]
    by_cases h : (u.2++v.2).length ≤ 1
    · have w : Known Y q := by
        refine ⟨h,fun x y same => ?_⟩
        change g _ _ = g _ _
        exact congr (congrArg g (a.2 x y (fun i k => same i (mem_append_left _ k))))
          (c.2 x y (fun i k => same i (mem_append_right _ k)))
      rw [← ap]
      apply ih (Y:=Y) (by rw [map_cons,ev]) (by rw [ap];exact nd) _ (by rw [ap];exact eq)
      intro t m
      rcases mem_cons.mp m with rfl|m
      · exact w
      · exact tail t m
    have l := a.1
    have k := c.1
    rw [length_append] at h
    obtain ⟨i,hi⟩ := length_eq_one_iff.mp (show u.2.length=1 by omega)
    obtain ⟨j,hj⟩ := length_eq_one_iff.mp (show v.2.length=1 by omega)
    have p : active (u::v::vs) = i::j::active vs := by
      simp only [active,flatMap_cons,hi,hj,singleton_append]
    rw [p] at nd eq ⊢
    by_cases many : 3 ≤ (active vs).length
    · exact False.elim (forbid (g:=g) nd many hi hj a c tail eq (by rw [ev]; exact tr.based))
    · simp only [length_cons];omega
  | duplicate _ ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp form
    let q : Tag := (u.1,[])
    let Z := fun (x : V) (i : Nat) => if i ∈ u.2 then false else x i
    have a := ko u mem_cons_self
    have d : (u.2 ++ active us).Nodup := nd
    have off (x : V) (i : Nat) (hi : i ∈ active us) : Z x i = x i :=
      ite_eq_right (fun h => (nodup_append.mp d).2.2 i h i hi rfl)
    have cq : Known (Y ∘ Z) q := by
      refine ⟨Nat.zero_le _,fun x y _ => a.2 (Z x) (Z y) ?_⟩
      intro i hi
      simp [Z,hi]
    have p : active (q::q::us) = active us := by simp [active,q]
    have h := ih (ts:=q::q::us) (Y:=Y ∘ Z) (by rw [map_cons,map_cons,eu])
      (by rw [p];exact (nodup_append.mp d).2.1)
      (by
        intro t m
        simp only [mem_cons,or_self_left] at m
        rcases m with rfl|m
        · exact cq
        have a := ko t (mem_cons_of_mem _ m)
        refine ⟨a.1,fun x y same => a.2 (Z x) (Z y) ?_⟩
        intro i hi
        have t : i ∈ active us := mem_flatMap.mpr ⟨t,m,hi⟩
        rw [off x i t,off y i t,same i hi])
      (by
        intro x
        have z : u.2.map (Z x) = replicate u.2.length false :=
          map_eq_replicate_iff.mpr (fun i hi => by simp [Z,hi])
        have e : (active us).map (Z x) = (active us).map x :=
          map_congr_left (off x)
        rw [Function.comp_apply,eq,p,value,value,test,test,
          show active (u::us) = u.2++active us from rfl,map_append,z,e,count_append,
          count_replicate]
        simp)
    rw [p] at h
    rw [show active (u::us) = u.2++active us from rfl,length_append]
    have z := a.1
    omega
  | perm pe _ ih =>
    obtain ⟨zs,p,e⟩ := DeltaTokens.lift_perm pe form
    have h : (active ts).Perm (active zs) := e.flatMap_right Prod.snd
    rw [h.length_eq]
    refine ih p (h.nodup_iff.mp nd) (fun u m => ko u (e.mem_iff.mpr m)) ?_
    intro x
    rw [eq,value,value,test,test,(h.map x).count_eq]

private theorem join_duplicate (a : W) (fs : List W)
    (m : a ∈ fs) (h : Recipe F b (a::fs)) : Recipe F (b+1) fs := by
  classical
  have p := perm_cons_erase m
  exact .perm p (.duplicate (.perm (p.cons _).symm h))

private theorem initial {extra cs : List W}
    (allow : ∀ g ∈ extra, Allowed raw N g)
    (fixed : ∀ g ∈ cs, ∃ c : Bool, g = fun _ => c)
    (p : Recipe (value r s (range N)) b (cs ++ (range N).map raw ++ extra)) :
    N ≤ b + extra.length + 4 := by
  induction extra generalizing b cs with
  | nil =>
    rw [append_nil] at p
    let ts : List Tag := (cs.map fun g => (g,[])) ++ (range N).map (fun i => (raw i,[i]))
    have h : active ts = range N := by
      simp [active,ts,flatMap_map]
    have w : (active ts).length ≤ b+4 := by
      apply track p (by simp [ts,Function.comp_def]) (by rw [h];exact nodup_range)
        (Y:=id) _ (by rw [h]; exact fun _ => rfl)
      intro u m
      rcases mem_append.mp m with a|a
      · obtain ⟨g,hg,rfl⟩ := mem_map.mp a
        obtain ⟨c,rfl⟩ := fixed g hg
        exact ⟨Nat.zero_le _,fun _ _ _ => rfl⟩
      · obtain ⟨i,_,rfl⟩ := mem_map.mp a
        exact ⟨Nat.le_refl _,fun _ _ e => e _ mem_cons_self⟩
    rwa [h,length_range] at w
  | cons g gs ih =>
    have hp := Recipe.perm perm_middle.symm p
    have rest := fun t ht => allow t (mem_cons_of_mem g ht)
    rcases allow g mem_cons_self with ⟨i,hi,rfl⟩|⟨c,rfl⟩
    · have mg : raw i ∈ cs ++ (range N).map raw ++ gs :=
        mem_append_left _ (mem_append_right _ (mem_map_of_mem (mem_range.mpr hi)))
      have x := ih rest fixed (join_duplicate _ _ mg hp)
      rw [length_cons];omega
    · have x := ih rest (cs:=(fun _ => c)::cs) (b:=b) (by
        intro g h
        rcases mem_cons.mp h with rfl|m
        · exact ⟨c,rfl⟩
        · exact fixed _ m) hp
      rw [length_cons];omega

/-- An elementary ordinary size bound. Stockmeyer's asymptotic lower
    bound is stronger, but no external result is needed for exclusion. -/
theorem cost (r N : Nat) (s : Bool) (large : 4 ≤ N) : 2*N ≤ solo N (test r s) + 5 := by
  obtain ⟨C,len,ok⟩ := solo_optimal N (test r s)
  have h (i : Nat) : Allowed raw N (fun x : V => ((range N).map x)[i]?.getD false) := by
    by_cases v : i < N
    · exact .inl ⟨i,v,by funext x;simp [raw,v]⟩
    · exact .inr ⟨false,by funext x;rw [getElem?_eq_none (by simp;omega)];rfl⟩
  obtain ⟨b,gs,cap,allow,p⟩ := DeltaBase.start C (fun x : V => (range N).map x)
    raw N h (fun x => (ok _ ((cube_mem _ _).mpr (by simp))).symm) (full r N s large)
  have z := initial (cs:=[]) allow (fun _ h => by contradiction) p
  omega

end DeltaModFour
