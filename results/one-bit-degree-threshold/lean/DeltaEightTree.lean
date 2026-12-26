import DeltaEightCert

/- Each live signal is tagged by a mask of input coordinates. The masks
   are disjoint. Once a signal is duplicated, its mask becomes free,
   and all later gates may read those coordinates simultaneously. -/
namespace DeltaEight
open DeltaBase Cone List

private abbrev Tag := Nat × Sig
private def Apart (x y : Tag) := x.1 &&& y.1 = 0
private def State (r : Nat) (fs : List Sig) : Prop :=
  ∃ ts : List Tag, ts.map Prod.snd = fs ∧
    (∀ p ∈ ts, p.1 ∈ supports r ∧ Local (r ||| p.1) p.2) ∧ ts.Pairwise Apart

variable {r s t b : Nat} {fs gs : List Sig} {u v F : Sig}

private theorem uncons {ts : List Tag} (h : ts.map Prod.snd = u :: fs) :
    ∃ m us, ts = (m,u)::us ∧ us.map Prod.snd = fs := by
  cases ts with
  | nil => contradiction
  | cons p ts =>
    obtain ⟨m,f⟩ := p
    rw [map_cons, cons.injEq] at h
    exact ⟨m,ts,by rw [← h.1],h.2⟩

private theorem lift_perm {ts : List Tag} (p : fs.Perm gs) (h : ts.map Prod.snd = fs) :
    ∃ us : List Tag, us.map Prod.snd = gs ∧ ts.Perm us := by
  induction p generalizing ts with
  | nil => exact ⟨ts,h,.refl _⟩
  | cons f _ ih =>
    obtain ⟨m,vs,rfl,k⟩ := uncons h
    obtain ⟨us,eq,pr⟩ := ih k
    exact ⟨(m,f)::us,by rw [map_cons,eq],pr.cons _⟩
  | swap f g _ =>
    obtain ⟨m,vs,rfl,k⟩ := uncons h
    obtain ⟨n,us,rfl,e⟩ := uncons k
    exact ⟨(n,f)::(m,g)::us,by rw [map_cons,map_cons,e],.swap _ _ _⟩
  | trans _ _ i j =>
    obtain ⟨_,h,p⟩ := i h
    obtain ⟨_,e,q⟩ := j h
    exact ⟨_,e,p.trans q⟩

private theorem permute (st : State r fs) (p : fs.Perm gs) : State r gs := by
  obtain ⟨ts,h,a,l⟩ := st
  obtain ⟨us,e,q⟩ := lift_perm p h
  exact ⟨us,e,fun x hx => a x (q.mem_iff.mpr hx),
    (q.pairwise_iff (fun {x y} (z : Apart x y) => by
      unfold Apart; rw [Nat.and_comm]; exact z)).mp l⟩

private theorem needs (h : Faces F) : Needs F raw 8 := by
  intro i hi
  obtain ⟨x,y,e,l⟩ := essential h i hi
  refine ⟨x,y,fun j _ ji => ?_,l⟩
  have q := congrArg (fun a : Nat => a.testBit j) e
  simpa [raw,Nat.testBit_or,Nat.testBit_two_pow,Ne.symm ji] using q

private theorem outside {x y s t : Nat}
    (dis : s &&& t = 0) (same : x ||| s = y ||| s) : x &&& t = y &&& t := by
  have v := congrArg (fun a => a &&& t) same
  simpa only [Nat.and_or_distrib_right,dis,Nat.or_zero] using v

private theorem terminal (h : Faces F) (hr : r ∈ freeMasks) (st : State r [u])
    (out : Based F [u]) : False := by
  obtain ⟨ts,e,ok,_⟩ := st
  obtain ⟨s,_,rfl,_⟩ := uncons e
  obtain ⟨mem,loc⟩ := ok (s,u) mem_cons_self
  have test : freeMasks.all (fun k => (supports k).all fun m =>
      (range 8).any fun j => 2^j &&& (k ||| m) == 0) = true := by decide +kernel
  obtain ⟨i,hi,dis⟩ := any_eq_true.mp (all_eq_true.mp (all_eq_true.mp test r hr) s mem)
  obtain ⟨x,y,ec,l⟩ := essential h _ (mem_range.mp hi)
  apply l
  apply out
  intro f hf
  obtain rfl := mem_singleton.mp hf
  exact loc x y (outside (beq_iff_eq.mp dis) ec)

private theorem distr (hr : r ∈ freeMasks) (hs : s ∈ supports r) : s &&& r = 0 := by
  have test : freeMasks.all (fun k => (supports k).all fun m => m &&& k == 0) = true := by
    decide +kernel
  exact beq_iff_eq.mp (all_eq_true.mp (all_eq_true.mp test r hr) s hs)

private theorem wider {u : Sig} (loc : Local s u) (sub : t &&& s = s) : Local t u := by
  intro x y e
  apply loc
  have z := congrArg (fun k => k &&& s) e
  simpa only [Nat.and_assoc,sub] using z

private theorem merge (h : Faces F) (hr : r ∈ freeMasks) (st : State r (u :: v :: fs))
    (g : Op) (go : Based F (join g u v :: fs)) : State r (join g u v :: fs) := by
  obtain ⟨ts,k0,ok,p⟩ := st
  obtain ⟨s,rs,rfl,k1⟩ := uncons k0
  obtain ⟨t,ws,rfl,k⟩ := uncons k1
  obtain ⟨a,l⟩ := ok (s,u) mem_cons_self
  obtain ⟨c,q⟩ := ok (t,v) (by simp)
  change s ∈ supports r at a
  change t ∈ supports r at c
  obtain ⟨ps,pp⟩ := pairwise_cons.mp p
  obtain ⟨pt,ww⟩ := pairwise_cons.mp pp
  have dis : s &&& t = 0 := ps _ mem_cons_self
  have ds := distr hr a
  have dt := distr hr c
  have dr : (s ||| t) &&& r = 0 := by rw [Nat.and_or_distrib_right,ds,dt,Nat.or_zero]
  have apart (p : Tag) (hp : p ∈ ws) : (s ||| t) &&& p.1 = 0 := by
    have one : s &&& p.1 = 0 := ps p (mem_cons_of_mem _ hp)
    have two : t &&& p.1 = 0 := pt p hp
    rw [Nat.and_or_distrib_right,one,two,Nat.or_zero]
  have inner (p : Tag) (hp : p ∈ ws) := ok p (mem_cons_of_mem _ (mem_cons_of_mem _ hp))
  have eqs : Local (r ||| (s ||| t)) u := by
    apply wider l
    change (r ||| (s ||| t)) &&& (r ||| s) = (r ||| s)
    rw [Nat.and_or_distrib_left,Nat.and_or_distrib_right,Nat.and_self,dr,Nat.or_zero,
      Nat.and_or_distrib_right,Nat.and_comm r,ds,Nat.zero_or,Nat.and_or_distrib_right,
      Nat.and_self,Nat.and_comm t,dis,Nat.or_zero]
  have eqt : Local (r ||| (s ||| t)) v := by
    apply wider q
    change (r ||| (s ||| t)) &&& (r ||| t) = (r ||| t)
    rw [Nat.and_or_distrib_left,Nat.and_or_distrib_right,Nat.and_self,dr,Nat.or_zero,
      Nat.and_or_distrib_right,Nat.and_comm r,dt,Nat.zero_or,Nat.and_or_distrib_right,
      Nat.and_self,dis,Nat.zero_or]
  have loc : Local (r ||| (s ||| t)) (join g u v) :=
    fun x y e => by rw [join,join,eqs x y e,eqt x y e]
  have permitted : s ||| t ∈ supports r := by
    apply combine h hr a c dis loc
    intro x y eq same
    apply go
    intro f hf
    rcases mem_cons.mp hf with rfl|hf
    · exact same
    rw [← k] at hf
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hf
    exact (inner p hp).2 _ _ (outside
      (by rw [Nat.and_or_distrib_left,dr,apart _ hp,Nat.or_zero]) eq)
  refine ⟨(s ||| t,join g u v)::ws,by rw [map_cons,k],?_,pairwise_cons.mpr ⟨apart,ww⟩⟩
  intro p hp
  rcases mem_cons.mp hp with rfl|hp
  · exact ⟨permitted,loc⟩
  · exact inner p hp

private theorem duplicate (st : State 0 (u :: fs)) :
    ∃ s ∈ freeMasks, State s (u :: u :: fs) := by
  obtain ⟨ts,k0,ok,p⟩ := st
  obtain ⟨s,ws,rfl,k⟩ := uncons k0
  obtain ⟨a,l⟩ := ok (s,u) mem_cons_self
  change s ∈ supports 0 at a
  obtain ⟨ps,ww⟩ := pairwise_cons.mp p
  have test : (supports 0).all (fun m => decide (m ∈ freeMasks ∧ 0 ∈ supports m) &&
      (supports 0).all (fun t => decide (m &&& t ≠ 0 ∨ t ∈ supports m))) = true := by
    decide +kernel
  obtain ⟨legal,others⟩ := Bool.and_eq_true_iff.mp (all_eq_true.mp test s a)
  obtain ⟨hr,hz⟩ := of_decide_eq_true legal
  refine ⟨s,hr,(0,u)::(0,u)::ws,by rw [map_cons,map_cons,k],?_,?_⟩
  · intro q hq
    have lab : Local (s ||| 0) u := by simpa only [Nat.or_zero,Nat.zero_or] using l
    rcases mem_cons.mp hq with rfl|hq
    · exact ⟨hz,lab⟩
    rcases mem_cons.mp hq with rfl|hq
    · exact ⟨hz,lab⟩
    obtain ⟨mem,loc⟩ := ok q (mem_cons_of_mem _ hq)
    have dis : s &&& q.1 = 0 := ps q hq
    refine ⟨(of_decide_eq_true (all_eq_true.mp others _ mem)).resolve_left (fun ne => ne dis),?_⟩
    apply wider loc
    rw [Nat.zero_or,Nat.and_or_distrib_right,dis,Nat.and_self,Nat.zero_or]
  · exact pairwise_cons.mpr ⟨fun _ _ => Nat.zero_and _,
      pairwise_cons.mpr ⟨fun _ _ => Nat.zero_and _,ww⟩⟩

private theorem impossible (h : Faces F) (use : Recipe F b fs)
    (le : b ≤ 1) (unpaid : 0 < b → r = 0) (hr : r ∈ freeMasks) (st : State r fs) : False := by
  induction use generalizing r with
  | terminal h' => exact terminal h hr st h'
  | merge k ih => exact ih le unpaid hr (merge h hr st _ k.based)
  | duplicate _ ih =>
    rw [unpaid (by omega)] at st
    obtain ⟨s,a,c⟩ := duplicate st
    exact ih (by omega) (fun _ => by omega) a c
  | perm p _ ih => exact ih le unpaid hr (permute st p)

private theorem initial : State 0 ((range 8).map raw) := by
  refine ⟨(range 8).map (fun i => (2^i,raw i)),by rw [map_map];rfl,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    have legal : (range 8).all (fun i => decide (2^i ∈ supports 0)) = true := by decide +kernel
    refine ⟨of_decide_eq_true (all_eq_true.mp legal i hi),?_⟩
    intro x y e
    have same := congrArg (fun k : Nat => k.testBit i) e
    simpa [raw,Nat.zero_or,Nat.testBit_and,Nat.testBit_two_pow] using same
  · rw [pairwise_map]
    change (range 8).Pairwise (fun i j : Nat => 2^i &&& 2^j = 0)
    decide +kernel

theorem estimate (C : Circuit) (inp : Nat → List Bool)
    (ok : ∀ i : Nat, DeltaBase.Allowed raw 8 (fun x => (inp x)[i]?.getD false))
    (h : Faces (fun x => eval C (inp x) [])) : 9 ≤ C.gates.length := by
  obtain ⟨b,extra,le,allowed,recp⟩ := start C inp raw 8 ok (fun _ => rfl) (needs h)
  apply Nat.le_of_not_gt
  intro lt
  have zero : 0 ∈ freeMasks := by decide
  cases extra with
  | nil =>
    rw [append_nil] at recp
    exact impossible h recp (by omega) (fun _ => rfl) zero initial
  | cons f xs =>
    rw [length_cons] at le
    have e : xs = [] := length_eq_zero_iff.mp (by omega)
    subst xs
    have recp' := Recipe.perm perm_append_comm recp
    rcases allowed f mem_cons_self with ⟨i,hi,rfl⟩|⟨c,rfl⟩
    · classical
      have p := perm_cons_erase (show raw i ∈ (range 8).map raw from
        mem_map.mpr ⟨i,mem_range.mpr hi,rfl⟩)
      have dup := Recipe.duplicate (Recipe.perm (p.symm.cons (raw i)) recp')
      exact impossible h dup (by omega) (fun _ => rfl) zero (permute initial p)
    · apply impossible h recp' (by omega) (fun _ => rfl) zero
      obtain ⟨ts,k,l,p⟩ := initial
      refine ⟨(0,fun _ => c)::ts,by rw [map_cons,k];rfl,?_,pairwise_cons.mpr
        ⟨fun _ _ => Nat.zero_and _,p⟩⟩
      intro q hq
      rcases mem_cons.mp hq with rfl|hq
      · exact ⟨show 0 ∈ supports 0 by decide,fun _ _ _ => rfl⟩
      · exact l q hq

end DeltaEight
