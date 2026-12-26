import DeltaTokens
import TailMin
import LiftDecoder

/- A limitation of lower bounds obtained by counting necessary raw inputs.
   The decoder is unrestricted after seeing one cheap bit and the selected
   raw inputs. The result applies to any circuit, including iterated lifts. -/
namespace DeltaVisibility
open List HalfFamily Cone DeltaBase DeltaRecipe TailMin

abbrev Fn := Signal Bits

/-- Holding these raw inputs and the helper fixed determines the answer. -/
def Determines (N : Nat) (F E : Fn) (is : List Nat) : Prop :=
  ∀ x ∈ cube N, ∀ y ∈ cube N, E x = E y →
    (∀ i ∈ is, x[i]?.getD false = y[i]?.getD false) → F x = F y

/-- A lower bound on the number of raw inputs that must remain visible. -/
def Requires (N H V : Nat) (F : Fn) : Prop :=
  ∀ E, solo N E < H → ∀ is, Determines N F E is → V ≤ is.length

private abbrev Tag := Fn × List Nat
private abbrev leaves (xs : List Tag) := (xs.map Prod.snd).flatten
private abbrev mergeTag (g : Op) (u v : Tag) : Tag :=
  (join g u.1 v.1, u.2 ++ v.2)
private abbrev eraseTag (u : Tag) : Tag := (u.1,[])

/-- The fixed list of paid gates computes every live wire. The raw inputs
    of a live wire belong either to its tag or to the shared bank. -/
private def Ready (gs : List Gate) (bank : List Nat) (xs : List Tag) : Prop :=
  ∀ u ∈ xs, (∃ w, ∀ x, Cone.read x [] (run x [] gs) w = u.1 x) ∧
    ∀ x y, (∀ i ∈ bank ++ u.2, x[i]?.getD false = y[i]?.getD false) → u.1 x = u.1 y

variable {N H L V b : Nat} {F : Fn} {xs ys : List Tag}
  {u v : Tag} {bank : List Nat} {gs : List Gate}

private theorem length_perm (p : xs.Perm ys) :
    (leaves xs).length = (leaves ys).length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [leaves,map_cons,flatten_cons,length_append] at *; omega
  | swap => simp only [leaves,map_cons,flatten_cons,length_append]; omega
  | trans _ _ i j => exact i.trans j

private theorem merge (g : Op) (ok : Ready gs bank (u :: v :: xs)) :
    ∃ ds, ds.length = gs.length + 1 ∧ Ready ds bank (mergeTag g u v :: xs) := by
  obtain ⟨⟨w,a⟩,c⟩ := ok u mem_cons_self
  obtain ⟨⟨z,d⟩,e⟩ := ok v (mem_cons_of_mem _ mem_cons_self)
  let step : Gate := ⟨g,w,z⟩
  refine ⟨step :: gs,rfl,?_⟩
  intro t ht
  rcases mem_cons.mp ht with rfl|h
  · refine ⟨⟨.gate 0,fun x => congr (congrArg g (a x)) (d x)⟩,?_⟩
    intro x y eq
    have r := c x y (fun i hi => eq i (by
      simp only [mem_append] at hi ⊢; exact hi.imp_right Or.inl))
    have s := e x y (fun i hi => eq i (by
      simp only [mem_append] at hi ⊢; exact hi.imp_right Or.inr))
    change g (u.1 x) (v.1 x) = g (u.1 y) (v.1 y)
    exact congr (congrArg g r) s
  · obtain ⟨⟨r,k⟩,q⟩ := ok t (mem_cons_of_mem _ (mem_cons_of_mem _ h))
    exact ⟨⟨Aggregate.push 1 r,fun x => (Aggregate.carry gs [step] x [] r).trans (k x)⟩,q⟩

private theorem duplicate (ok : Ready gs bank (u :: xs)) :
    Ready gs (bank ++ u.2) (eraseTag u :: eraseTag u :: xs) := by
  intro t ht
  have one := ok u mem_cons_self
  simp only [mem_cons,or_self_left] at ht
  rcases ht with rfl|h
  · exact ⟨one.1,fun x y eq => one.2 x y (fun i hi => eq i (mem_append_left _ hi))⟩
  · obtain ⟨a,c⟩ := ok t (mem_cons_of_mem _ h)
    refine ⟨a,fun x y eq => c x y (fun i hi => eq i ?_)⟩
    rw [append_assoc]
    exact mem_append.mpr ((mem_append.mp hi).imp_right (mem_append_right _))

private theorem cut (hard : Requires N H V F)
    (s : Steps F b ((u :: xs).map Prod.fst))
    (ok : Ready gs bank (u :: xs)) (cheap : gs.length < H)
    (cap : bank.length + (leaves (u :: xs)).length ≤ L) : u.2.length ≤ L-V := by
  obtain ⟨w,ev⟩ := (ok u mem_cons_self).1
  have small : solo N u.1 < H := Nat.lt_of_le_of_lt
    (solo_le (D:=⟨gs,w⟩) (fun x _ => ev x)) cheap
  have low : V ≤ (bank ++ leaves xs).length := by
    apply hard u.1 small
    intro x _ y _ same agree
    apply s.based
    intro f hf
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hf
    rcases mem_cons.mp ht with rfl|h
    · exact same
    · apply (ok t (mem_cons_of_mem _ h)).2
      intro i hi
      apply agree
      apply mem_append.mpr
      apply Or.imp_right _ (mem_append.mp hi)
      exact fun h' => mem_flatten.mpr ⟨_,mem_map.mpr ⟨t,h,rfl⟩,h'⟩
  simp only [leaves,map_cons,flatten_cons,length_append] at cap low
  omega

private theorem account {fs : List Fn}
    (hard : Requires N H V F) (s : Steps F b fs) (e : xs.map Prod.fst = fs)
    (ok : Ready gs bank xs) (cap : gs.length + xs.length + b ≤ H+1)
    (count : bank.length + (leaves xs).length ≤ L)
    (small : ∀ t ∈ xs, t.2.length ≤ 2*(L-V)) :
    (leaves xs).length ≤ (b+2)*(L-V) := by
  induction s generalizing xs bank gs with
  | terminal =>
    obtain ⟨u,rfl,_⟩ := map_eq_singleton_iff.mp e
    simpa only [leaves,map_cons,map_nil,flatten_cons,flatten_nil,append_nil] using
      small u mem_cons_self
  | @merge b g _ _ _ nxt ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp e
    obtain ⟨v,vs,rfl,rfl,ev⟩ := map_eq_cons_iff.mp eu
    have old : Steps F b ((u::v::vs).map Prod.fst) := by
      rw [map_cons,map_cons,ev];exact .merge nxt
    have cheap : gs.length < H := by simp only [length_cons] at cap;omega
    have a := cut hard old ok cheap count
    have p : (u::v::vs).Perm (v::u::vs) := .swap _ _ _
    have c := cut hard (Steps.perm (p.map Prod.fst).symm old)
      (gs:=gs) (bank:=bank) (fun t ht => ok t (p.mem_iff.mpr ht)) cheap
      (by rw [← length_perm p];exact count)
    obtain ⟨ds,len,h⟩ := merge g ok
    have same : leaves (mergeTag g u v :: vs) = leaves (u::v::vs) := by
      simp only [leaves,map_cons,flatten_cons,mergeTag,append_assoc]
    rw [← same]
    apply ih (by rw [map_cons,ev]) h (by simp only [length_cons,len] at cap ⊢;omega)
      (by rw [same];exact count)
    intro t ht
    rcases mem_cons.mp ht with rfl|h'
    · simp only [length_append];omega
    · exact small _ (mem_cons_of_mem _ (mem_cons_of_mem _ h'))
  | @duplicate b _ _ nxt ih =>
    obtain ⟨u,us,rfl,rfl,eu⟩ := map_eq_cons_iff.mp e
    have old : Steps F (b+1) ((u::us).map Prod.fst) := by
      rw [map_cons,eu];exact .duplicate nxt
    have a := cut hard old ok (by simp only [length_cons] at cap;omega) count
    have h := ih (by rw [map_cons,map_cons,eu]) (duplicate ok)
      (by simp only [length_cons] at cap ⊢;omega)
      (by simp only [leaves,map_cons,flatten_cons,eraseTag,nil_append,length_append] at count ⊢;omega)
      (by
        intro t ht
        simp only [mem_cons,or_self_left] at ht
        rcases ht with rfl|h
        · exact Nat.zero_le _
        · exact small _ (mem_cons_of_mem _ h))
    rw [show b+1+2=b+2+1 by omega,Nat.succ_mul]
    simp only [leaves,map_cons,flatten_cons,eraseTag,nil_append,length_append] at h ⊢
    omega
  | perm pe _ ih =>
    obtain ⟨ys,h,pr⟩ := DeltaTokens.lift_perm pe e
    rw [length_perm pr]
    exact ih h (gs:=gs) (bank:=bank) (fun t ht => ok t (pr.mem_iff.mpr ht))
      (by rw [← pr.length_eq];exact cap) (by rw [← length_perm pr];exact count)
      (fun t ht => small t (pr.mem_iff.mpr ht))

private theorem init (fs : List Fn)
    (raw : ∀ f ∈ fs, (∃ i : Nat, f = fun x => x[i]?.getD false) ∨
      (∃ c : Bool, f = fun _ => c)) :
    ∃ xs : List Tag, xs.map Prod.fst = fs ∧ Ready [] [] xs ∧
      (leaves xs).length = xs.length ∧ ∀ t ∈ xs, t.2.length = 1 := by
  induction fs with
  | nil => exact ⟨[],rfl,fun _ h => False.elim (not_mem_nil h),rfl,
      fun _ h => False.elim (not_mem_nil h)⟩
  | cons f fs ih =>
    obtain ⟨xs,eq,h,l,a⟩ := ih (fun t ht => raw t (mem_cons_of_mem _ ht))
    obtain ⟨i,ok⟩ : ∃ i, Ready [] [] [(f,[i])] := by
      rcases raw f mem_cons_self with ⟨i,rfl⟩|⟨c,rfl⟩
      · refine ⟨i,?_⟩
        intro t ht
        obtain rfl := mem_singleton.mp ht
        exact ⟨⟨.input i,fun _ => rfl⟩,fun _ _ same => same _ mem_cons_self⟩
      · refine ⟨0,?_⟩
        intro t ht
        obtain rfl := mem_singleton.mp ht
        exact ⟨⟨.fixed c,fun _ => rfl⟩,fun _ _ _ => rfl⟩
    refine ⟨(f,[i])::xs,by rw [map_cons,eq],?_,?_,?_⟩
    · intro t ht
      rcases mem_cons.mp ht with rfl|m
      · exact ok _ mem_cons_self
      · exact h _ m
    · simp only [leaves,map_cons,flatten_cons,length_append,length_cons,length_nil] at l ⊢
      omega
    · intro t ht
      rcases mem_cons.mp ht with rfl|m
      · rfl
      · exact a _ m

/-- L counts occurrences of leaves in a backward trace with shared wires
    identified. The trace uses at most H+1-L extra copies. -/
theorem leaf_bound (pos : 0 < H) (size : solo N F ≤ H) (hard : Requires N H V F) :
    ∃ L, V ≤ L ∧ L ≤ H+1 ∧ L ≤ (H+1-L+2)*(L-V) := by
  obtain ⟨C,len,ok⟩ := solo_optimal N F
  let f := fun x => eval C x []
  have hr : Requires N H V f := by
    intro E h is det
    exact hard E h is (fun x hx y hy same eq =>
      (ok x hx).symm.trans ((det x hx y hy same eq).trans (ok y hy)))
  obtain ⟨b,fs,lim,raw,s⟩ := DeltaRecipe.start C id
  obtain ⟨xs,e,start,l,a⟩ := init fs raw
  have cap : 0 + xs.length + b ≤ H+1 := by
    rw [← e,length_map] at lim;omega
  have v : V < xs.length := by
    cases xs with
    | nil =>
      rw [← e] at s
      have ne {k : Nat} {us : List Fn} (p : Steps f k us) : 0 < us.length := by
        induction p with
        | terminal => exact Nat.zero_lt_succ _
        | merge => exact Nat.zero_lt_succ _
        | duplicate => exact Nat.zero_lt_succ _
        | perm pe _ ih => rw [pe.length_eq];exact ih
      exact False.elim (Nat.lt_irrefl 0 (ne s))
    | cons u us =>
      rw [← e] at s
      have c := cut (L:=(u::us).length) hr s start pos (by rw [l,length_nil];omega)
      have t := a u mem_cons_self
      omega
  have h := account (L:=xs.length) hr s e start cap (by rw [l,length_nil];omega)
    (fun t ht => by rw [a t ht];omega)
  rw [l] at h
  exact ⟨xs.length,by omega,by omega,
    Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))⟩

private theorem amgm (x y : Nat) : 4*(x*y) ≤ (x+y)^2 := by
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x]
  rcases Nat.le_total x y with h|h
  · have t := Nat.mul_le_mul_right (y-x) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at t
    have p := Nat.mul_le_mul_left x h
    have q := Nat.mul_le_mul_right y h
    omega
  · have t := Nat.mul_le_mul_right (x-y) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at t
    have p := Nat.mul_le_mul_right x h
    have q := Nat.mul_le_mul_left y h
    omega

/-- A pure visibility lower bound on the private circuit size incurs a
    square-root loss, independently of the construction of the function. -/
theorem square (pos : 0 < H) (size : solo N F ≤ H) (hard : Requires N H V F) :
    4*(H+3) ≤ (H-V+4)^2 := by
  obtain ⟨L,h,l,c⟩ := leaf_bound pos size hard
  have p : H+3 ≤ (H+1-L+2)*(L-V+1) := by rw [Nat.mul_succ];omega
  exact Nat.le_trans (Nat.mul_le_mul_left 4 p) (Nat.le_trans (amgm _ _)
    (Nat.pow_le_pow_left (by omega) 2))

private theorem normalize {is : List Nat} {E : Fn} (det : Determines N F E is) :
    let W := fun i => decide (i ∈ is)
    ((range N).filter W).length ≤ is.length ∧
    ∀ x ∈ cube N, ∀ y ∈ cube N, LiftMap.Same N W x y → E x = E y → F x = F y := by
  let W := fun i => decide (i ∈ is)
  constructor
  · exact (show ((range N).filter W).Nodup from nodup_range.filter W).length_le_of_subset
      (fun _ h => of_decide_eq_true (mem_filter.mp h).2)
  · intro x hx y hy same eq
    apply det x hx y hy eq
    intro i hi
    by_cases less : i < N
    · rw [same i less (decide_eq_true hi)]
    · have a := (cube_mem _ _).mp hx
      have b' := (cube_mem _ _).mp hy
      rw [getElem?_eq_none (by omega : x.length ≤ i),getElem?_eq_none (by omega : y.length ≤ i)]

/-- The mask obstruction used in the parity lifts gives precisely this
    kind of bound. The extra three-response property is not needed here. -/
theorem of_robust
    (rb : ∀ W : Nat → Bool, ((range N).filter W).length < V → LiftMap.Robust N H F W) :
    Requires N H V F := by
  intro E cheap is det
  obtain ⟨len,same⟩ := normalize det
  obtain ⟨C,c,ok⟩ := solo_optimal N E
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨x,hx,y,hy,vis,eq,ne⟩ := (rb _ (Nat.lt_of_le_of_lt len low)).1 C (by omega)
  exact ne (same x hx y hy vis ((ok x hx).symm.trans (eq.trans (ok y hy))))

/-- A visibility bound implies a gate lower bound for the decoder. -/
theorem gates (size : solo N F = H) (pay : V ≤ H) (hard : Requires N H V F)
    (E : Fn) (cheap : solo N E < H) : V ≤ fee N E F := by
  obtain ⟨C,c,ev⟩ := solo_optimal N E
  obtain ⟨D,d,ok⟩ := optimal N E F
  apply Nat.le_of_not_gt
  intro low
  have valid : Rows.Realizes N F D C := by
    intro x hx
    rw [ev x hx,ok x hx]
  obtain ⟨W,l,v⟩ := LiftDecoder.mask valid (by omega)
  have a := hard E cheap ((range N).filter W) (by
    intro x hx y hy eq same
    have agree : LiftMap.Same N W x y := by
      intro i hi wi
      have t := same i (mem_filter.mpr ⟨mem_range.mpr hi,wi⟩)
      have a := (cube_mem _ _).mp hx
      have b' := (cube_mem _ _).mp hy
      rw [getElem?_eq_getElem (by omega : i < x.length),
        getElem?_eq_getElem (by omega : i < y.length),Option.getD_some,Option.getD_some] at t
      rw [getElem?_eq_getElem (by omega : i < x.length),
        getElem?_eq_getElem (by omega : i < y.length),t]
    rw [← ok x hx,← ok y hy,eq,v x hx y hy agree])
  omega

/-- There really is a cheap helper and a mask attaining a visibility cost
    on the square-root side of the bound. No size bound is placed on a
    decoder witnessing functional determination by the mask. -/
theorem witness (pos : 0 < H) (size : solo N F ≤ H) :
    ∃ (E : Fn) (W : Nat → Bool), solo N E < H ∧
      4*(H+3) ≤ (H-((range N).filter W).length+4)^2 ∧
      ∀ x ∈ cube N, ∀ y ∈ cube N, LiftMap.Same N W x y → E x = E y → F x = F y := by
  let P := fun k => ∃ (E : Fn) (is : List Nat), solo N E < H ∧
    Determines N F E is ∧ is.length = k
  have init : P N := by
    refine ⟨fun _ => false,range N,Nat.lt_of_le_of_lt
      (solo_le (D:=⟨[],.fixed false⟩) (fun _ _ => rfl)) pos,?_,length_range⟩
    intro x hx y hy _ same
    rw [LiftMap.bits_eq ((cube_mem _ _).mp hx) ((cube_mem _ _).mp hy)
      (fun i hi => same i (mem_range.mpr hi))]
  have least (k : Nat) (h : P k) : ∃ v, P v ∧ ∀ j, P j → v ≤ j := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases lo : ∃ j, j < k ∧ P j
      · obtain ⟨j,lt,q⟩ := lo; exact ih j lt q
      · exact ⟨k,h,fun j q => Nat.le_of_not_gt (fun lt => lo ⟨j,lt,q⟩)⟩
  obtain ⟨v,⟨E,is,cheap,det,l⟩,min⟩ := least N init
  have hard : Requires N H v F :=
    fun A c js d => min _ ⟨A,js,c,d,rfl⟩
  obtain ⟨len,same⟩ := normalize det
  refine ⟨E,_,cheap,?_,same⟩
  apply Nat.le_trans (square pos size hard)
  exact Nat.pow_le_pow_left (by omega) 2

end DeltaVisibility
