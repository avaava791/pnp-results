import DeltaQuadSupply
import DeltaQuadInit

namespace DeltaQuad.Forest
open List HalfFamily Cone DeltaBase DeltaRecipe DeltaDerivative DeltaCone
open TailMin (solo)

variable {N H b : Nat} {u v : Node} {ts : List Node} {F f : Bits → Bool}
  {g : DeltaBase.Op}

private theorem duplicated (pos : 0 < H) (eq : ∀ x ∈ cube N, F x = f x)
    (s : Steps F b (u.1::u.1::ts.map Prod.fst))
    (h : Clean N (u::ts)) (ne : u.2 ≠ []) (cap : (leaves (u::ts)).length + b ≤ H) :
    Gain N H f := by
  refine ⟨u.2,false,h.head.1,ne,h.head.2.1,?_,?_⟩
  · intro i hi k hk x hx
    exact twins (b:=b+1) (.duplicate s) h eq hi hk hx
  intro i hi j hj away
  let l := ts.map (charge j u.2)
  let p := twist u.2 false i j
  obtain ⟨c,hc⟩ := h.ok u mem_cons_self
  have a : Supply N p (u.1,0) := by
    left
    refine ⟨c,fun x hx => ?_⟩
    change u.1 (twist _ _ _ _ _) = c
    rw [hc _ (stays _ _ _ _ hx),pinned h hi away _ hx,Bool.false_xor]
  have ready : ∀ t ∈ (u.1,0)::(u.1,0)::l, Supply N p t := by
    intro t ht
    rcases mem_cons.mp ht with rfl|ht
    · exact a
    rcases mem_cons.mp ht with rfl|ht
    · exact a
    exact provide h.tail (h.head.2.2 _ hi) hj _ _ _ ht
  have budget' := budget h.tail u.2 j
  obtain ⟨E,cheap,d,val⟩ := finish pos (F:=F) (b:=b)
    (by simp only [map_cons,l,charged];exact s) ready
    (by
      simp only [map_cons,sum_cons,l]
      rw [cons,length_append] at cap
      split at budget' <;> omega)
  exact ⟨E,cheap,d,fun x hx => (val _ hx).trans (eq _ (stays _ _ _ _ hx))⟩

private theorem controlled (pos : 0 < H) (eq : ∀ x ∈ cube N, F x = f x)
    (s : Steps F b (DeltaBase.join g u.1 v.1::ts.map Prod.fst))
    (h : Clean N (u::v::ts)) (nu : u.2 ≠ []) (nv : v.2 ≠ [])
    (cap : (leaves (u::v::ts)).length + b ≤ H+1)
    (ctrl : ∃ a, ∀ z, g a z = g a false) : Gain N H f := by
  obtain ⟨a,force⟩ := ctrl
  obtain ⟨c,hc⟩ := h.ok u mem_cons_self
  refine ⟨u.2,a ^^ c,h.head.1,nu,h.head.2.1,?_,?_⟩
  · intro i hi k hk x hx
    exact twins (b:=b) (.merge s) h eq hi hk hx
  intro i hi j hj away
  let l := ts.map (charge j u.2)
  let p := twist u.2 (a ^^ c) i j
  have ready : ∀ t ∈ (DeltaBase.join g u.1 v.1,0)::l, Supply N p t := by
    intro t ht
    rcases mem_cons.mp ht with rfl|ht
    · left
      refine ⟨g a false,fun x hx => ?_⟩
      change g (u.1 (twist _ _ _ _ _)) _ = _
      rw [hc _ (stays _ _ _ _ hx),pinned h hi away _ hx,Bool.xor_assoc,Bool.xor_self,
        Bool.xor_false,force]
    have far : i ∉ leaves ts := fun q => h.head.2.2 _ hi (by rw [cons];exact mem_append_right _ q)
    exact provide h.tail.tail far hj _ _ _ ht
  have budget' := budget h.tail.tail u.2 j
  obtain ⟨E,cheap,d,val⟩ := finish pos (F:=F) (b:=b)
    (by simp only [map_cons,l,charged];exact s) ready
    (by
      simp only [map_cons,sum_cons,l]
      rw [cons,cons,length_append,length_append] at cap
      have := length_pos_iff.mpr nv
      split at budget' <;> omega)
  exact ⟨E,cheap,d,fun x hx => (val _ hx).trans (eq _ (stays _ _ _ _ hx))⟩

private theorem unary (g : Bool → Bool) :
    (∀ x, g x = g false) ∨ (∀ x, g x = (x ^^ g false)) := by
  by_cases h : g false = g true
  · left;intro x;cases x <;> simp [h]
  · right;intro x
    cases x
    · simp
    · revert h;cases g false <;> cases g true <;> decide

private theorem classify (g : DeltaBase.Op) (hu : Signed N u) (hv : Signed N v) :
    (∃ L, L <+ u.2 ++ v.2 ∧ Signed N (DeltaBase.join g u.1 v.1,L)) ∨
    (u.2 ≠ [] ∧ v.2 ≠ [] ∧ ∃ a, ∀ z, g a z = g a false) := by
  obtain ⟨c,eu⟩ := hu
  obtain ⟨d,ev⟩ := hv
  by_cases e : u.2 = []
  · left
    rcases unary (fun z => g c (z ^^ d)) with p|p
    · refine ⟨[],nil_sublist _,g c (false ^^ d),fun x hx => ?_⟩
      change g _ _ = (parity [] x ^^ _)
      rw [eu _ hx,ev _ hx,e,parity,Bool.false_xor,Bool.false_xor]
      exact p _
    · refine ⟨v.2,sublist_append_right _ _,g c (false ^^ d),fun x hx => ?_⟩
      change g _ _ = (parity v.2 x ^^ _)
      rw [eu _ hx,ev _ hx,e,parity,Bool.false_xor]
      exact p _
  by_cases k : v.2 = []
  · left
    rcases unary (fun z => g (z ^^ c) d) with p|p
    · refine ⟨[],nil_sublist _,g (false ^^ c) d,fun x hx => ?_⟩
      change g _ _ = (parity [] x ^^ _)
      rw [eu _ hx,ev _ hx,k,parity,Bool.false_xor,Bool.false_xor]
      exact p _
    · refine ⟨u.2,sublist_append_left _ _,g (false ^^ c) d,fun x hx => ?_⟩
      change g _ _ = (parity u.2 x ^^ _)
      rw [eu _ hx,ev _ hx,k,parity,Bool.false_xor]
      exact p _
  by_cases ctrl : ∃ a, ∀ z, g a z = g a false
  · exact .inr ⟨e,k,ctrl⟩
  have row (a z : Bool) : g a z = (z ^^ g a false) :=
    (unary (g a)).resolve_left (fun h => ctrl ⟨a,h⟩) z
  left
  rcases unary (fun z => g (z ^^ c) false) with p|p
  · refine ⟨v.2,sublist_append_right _ _,d ^^ g (false ^^ c) false,fun x hx => ?_⟩
    change g _ _ = (parity v.2 x ^^ _)
    rw [eu _ hx,ev _ hx,row]
    have q : g (parity u.2 x ^^ c) false = g (false ^^ c) false := p _
    rw [q,Bool.xor_assoc]
  · refine ⟨u.2++v.2,.refl _,d ^^ g (false ^^ c) false,fun x hx => ?_⟩
    change g _ _ = (parity (u.2++v.2) x ^^ _)
    rw [eu _ hx,ev _ hx,row,cat]
    have q : g (parity u.2 x ^^ c) false = (parity u.2 x ^^ g (false ^^ c) false) := p _
    rw [q]
    simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

private theorem find {fs : List (Bits → Bool)} (pos : 0 < H) (sz : solo N f = H)
    (eq : ∀ x ∈ cube N, F x = f x) (s : Steps F b fs) (h : Clean N ts)
    (form : ts.map Prod.fst = fs) (cap : (leaves ts).length + b ≤ H+1) :
    Gain N H f := by
  induction s generalizing ts with
  | terminal =>
    obtain ⟨u,rfl,rfl⟩ := map_eq_singleton_iff.mp form
    obtain ⟨c,ev⟩ := h.ok u mem_cons_self
    have price : solo N (fun _ => c) = 0 :=
      Nat.eq_zero_of_le_zero (TailMin.solo_le (D:=⟨[],.fixed c⟩) (fun _ _ => rfl))
    have ne : u.2 ≠ [] := by
      intro e
      have a : solo N f ≤ 0 := by
        apply TailMin.solo_le (D:=⟨[],.fixed c⟩)
        intro x hx
        rw [← eq _ hx,ev _ hx,e,parity,Bool.false_xor];rfl
      omega
    refine ⟨u.2,false,h.head.1,ne,h.head.2.1,?_,?_⟩
    · intro i hi k hk x hx
      exact twins (b:=0) .terminal h eq hi hk hx
    intro i hi j _ away
    refine ⟨fun _ => c,by rw [price];exact pos,false,fun x hx => ?_⟩
    rw [← eq _ (stays _ _ _ _ hx),ev _ (stays _ _ _ _ hx),pinned h hi away _ hx]
    simp
  | @merge b g A B rest nxt ih =>
    obtain ⟨u,t,rfl,rfl,e⟩ := map_eq_cons_iff.mp form
    obtain ⟨v,l,rfl,rfl,rfl⟩ := map_eq_cons_iff.mp e
    rcases classify g (h.ok u mem_cons_self) (h.ok v (by simp)) with ⟨L,sub,ok⟩|⟨nu,nv,ctrl⟩
    · let w : Node := (DeltaBase.join g u.1 v.1,L)
      have le : leaves (w::l) <+ leaves (u::v::l) := by
        rw [cons,cons,cons,← append_assoc]
        exact sub.append_right _
      have clean : Clean N (w::l) := by
        refine ⟨h.nd.sublist le,fun _ m => h.inside _ (le.subset m),?_⟩
        intro a ha
        rcases mem_cons.mp ha with rfl|m
        · exact ok
        exact h.tail.tail.ok _ m
      exact ih clean rfl (Nat.le_trans (Nat.add_le_add_right le.length_le _) cap)
    · exact controlled pos eq nxt h nu nv cap ctrl
  | @duplicate b A rest nxt ih =>
    obtain ⟨u,l,rfl,rfl,rfl⟩ := map_eq_cons_iff.mp form
    by_cases ne : u.2 = []
    · have z : leaves (u::u::l) = leaves (u::l) := by rw [cons,ne,nil_append]
      have clean : Clean N (u::u::l) := by
        refine ⟨by rw [z];exact h.nd,by rw [z];exact h.inside,?_⟩
        intro a m
        exact h.ok a (by simpa using m)
      exact ih clean rfl (by rw [z];omega)
    exact duplicated pos eq nxt h ne (by omega)
  | perm p _ ih =>
    obtain ⟨l,r,pr⟩ := DeltaTokens.lift_perm p form
    have u : (leaves ts).length = (leaves l).length := (pr.flatMap_right Prod.snd).length_eq
    exact ih (h.perm pr) r (by rw [← u];exact cap)

private def raw (i : Nat) (x : Bits) := x[i]?.getD false

private theorem initial (N : Nat) {fs : List (Bits → Bool)} (nd : fs.Nodup)
    (inp : ∀ g ∈ fs, (∃ i, g = raw i) ∨ (∃ c : Bool, g = fun _ => c)) :
    ∃ ts, Clean N ts ∧ ts.map Prod.fst = fs ∧ (leaves ts).length ≤ fs.length ∧
      ∀ i ∈ leaves ts, raw i ∈ fs := by
  induction fs with
  | nil =>
    exact ⟨[],⟨nodup_nil,by simp [leaves],by simp⟩,rfl,Nat.le_refl _,by simp [leaves]⟩
  | cons a fs ih =>
    obtain ⟨ne,d⟩ := nodup_cons.mp nd
    obtain ⟨ts,h,eq,l,r⟩ := ih d (fun _ m => inp _ (mem_cons_of_mem _ m))
    have one : ∃ L, Signed N (a,L) ∧ (L=[] ∨ ∃ i < N, L=[i] ∧ a=raw i) := by
      rcases inp a mem_cons_self with ⟨i,rfl⟩|⟨c,rfl⟩
      · by_cases hi : i < N
        · exact ⟨[i],⟨false,fun x _ => by simp [parity,raw]⟩,.inr ⟨i,hi,rfl,rfl⟩⟩
        · refine ⟨[],⟨false,fun x hx => ?_⟩,.inl rfl⟩
          have le : x.length ≤ i := by rw [(cube_mem _ _).mp hx];omega
          simp [parity,raw,getElem?_eq_none le]
      · exact ⟨[],⟨c,fun _ _ => by simp [parity]⟩,.inl rfl⟩
    obtain ⟨L,ok,v⟩ := one
    have clean : Clean N ((a,L)::ts) := by
      refine ⟨?_,?_,?_⟩
      · rcases v with rfl|⟨i,hi,rfl,rfl⟩
        · simpa using h.nd
        · rw [cons,singleton_append,nodup_cons]
          exact ⟨fun m => ne (r _ m),h.nd⟩
      · intro i m
        rw [cons] at m
        rcases mem_append.mp m with q|q
        · rcases v with rfl|⟨j,hj,rfl,_⟩
          · contradiction
          · have e : i=j := mem_singleton.mp q
            omega
        exact h.inside _ q
      · intro u m
        rcases mem_cons.mp m with rfl|q
        · exact ok
        exact h.ok _ q
    refine ⟨_,clean,by rw [map_cons,eq],?_,?_⟩
    · rw [cons,length_append,length_cons]
      rcases v with rfl|⟨j,_,rfl,_⟩ <;> simp only [length_nil,length_cons] <;> omega
    · intro i m
      rw [cons] at m
      rcases mem_append.mp m with q|q
      · rcases v with rfl|⟨j,_,rfl,rfl⟩
        · contradiction
        · rw [mem_singleton.mp q];exact mem_cons_self
      exact mem_cons_of_mem _ (r _ q)

/-- Every positive-cost target has a nonempty block allowing a
    simultaneous flip toward any outside coordinate. -/
theorem gain (sz : solo N f = H) (pos : 0 < H) : Gain N H f := by
  obtain ⟨F,b,fs,eq,s,cap,nd,inp⟩ := DeltaQuad.init sz
  obtain ⟨ts,h,form,l,_⟩ := initial N nd inp
  exact find pos sz eq s h form (by omega)

end DeltaQuad.Forest
