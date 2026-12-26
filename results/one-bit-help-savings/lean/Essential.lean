import Small

/- Disjoint arbitrary Boolean tasks. A private circuit is called short
   when it necessarily sees fewer inputs than its own block has bits.
   A witness to essentiality binds the other bits of just that block. -/
namespace Essential
open List HalfFamily Cone Cut
variable {V : Type}
noncomputable section
open scoped Classical

/-- On the ambient cube, each output depends only on its own block,
    and each bit of that block has at least one sensitivity witness. -/
structure Targets (ids : List V) (own : V → List Nat) (n : Nat) (f : V → Bits → Bool) : Prop where
  local_at : ∀ i ∈ ids, ∀ x ∈ cube n, ∀ y ∈ cube n,
    (∀ a ∈ own i, x[a]?.getD false = y[a]?.getD false) → f i x = f i y
  sensitive : ∀ i ∈ ids, ∀ a ∈ own i, ∃ x ∈ cube n, f i (Cone.flip x a) ≠ f i x

def Correct (P : Plan V) (ids : List V) (n : Nat) (f : V → Bits → Bool) :=
  ∀ x ∈ cube n, ∀ i ∈ ids, eval (P.localD i) x (enc P x) = f i x

/-- An unobserved bit can be selected for each nonempty remaining
    subset, and the bit may be different for different subsets. -/
def Peel (P : Plan V) (ids : List V) (own : V → List Nat) :=
  ∀ js : List V, js ⊆ ids → js.Nodup → js ≠ [] →
    ∃ i ∈ js, ∃ a ∈ own i, ∀ j ∈ js, ¬ Depends (P.localD j) a

def Conflict (P : Plan V) (ids : List V) (f : V → Bits → Bool) (x y : Bits) :=
  ∃ i ∈ ids, f i x ≠ f i y ∧ ∀ m, eval (P.localD i) x m = eval (P.localD i) y m

private def splice (n : Nat) (s : List Nat) (u v : Bits) : Bits :=
  List.ofFn fun j : Fin n =>
    if j.val ∈ s then u[j.val]?.getD false else v[j.val]?.getD false

private theorem splice_at (n : Nat) (s : List Nat) (u v : Bits) {j : Nat} (lt : j < n) :
    (splice n s u v)[j]?.getD false =
      if j ∈ s then u[j]?.getD false else v[j]?.getD false := by
  simp [splice, lt]

private theorem flipped {n : Nat} {x : Bits} (hx : x ∈ cube n) (a : Nat) :
    Cone.flip x a ∈ cube n :=
  (cube_mem _ _).mpr ((flip_length x a).trans ((cube_mem _ _).mp hx))

private theorem invisible {C : Circuit} {a : Nat} (no : ¬ Depends C a) (x m : Bits) :
    eval C (Cone.flip x a) m = eval C x m :=
  Classical.byContradiction fun ne => no ⟨x,m,ne⟩

private theorem double_len (a : Nat) (xs : List Bits) :
    (xs.flatMap (fun x => [x, Cone.flip x a])).length = 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [flatMap_cons,length_append,ih,length_cons]
    simp only [length_cons,length_nil]
    omega

/-- Build a set of inputs in pairwise conflict, holding all coordinates
    outside js fixed. Each doubling changes only one unread data bit. -/
private theorem packing {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (peel : Peel P ids own) :
    ∀ (fuel : Nat) (js : List V), js.length ≤ fuel → js ⊆ ids → js.Nodup →
      ∀ seed ∈ cube n, ∃ ys : List Bits, ys.length = 2^js.length ∧ ys ⊆ cube n ∧
        (∀ y ∈ ys, ∀ a < n, a ∉ js.flatMap own → y[a]?.getD false = seed[a]?.getD false) ∧
        ys.Pairwise (Conflict P js f) := by
  intro fuel
  induction fuel with
  | zero =>
    intro js cap _ _ seed hs
    have e : js = [] := length_eq_zero_iff.mp (by omega)
    subst js
    exact ⟨[seed], by simp [hs]⟩
  | succ fuel ih =>
    intro js cap sub nd seed hs
    by_cases nil : js = []
    · subst js
      exact ⟨[seed], by simp [hs]⟩
    obtain ⟨i,hi,a,ha,unread⟩ := peel js sub nd nil
    have ii := sub hi
    have alt := blk.inside i ii a ha
    obtain ⟨w,hw,changing⟩ := goal.sensitive i ii a ha
    let base := splice n (own i) w seed
    have hb : base ∈ cube n := by simp [base,splice,cube_mem]
    have smaller : js.erase i ⊆ ids := fun _ h => sub (mem_of_mem_erase h)
    obtain ⟨ys,len,inc,fix,pair⟩ := ih (js.erase i) (by rw [length_erase_of_mem hi]; omega)
      smaller (nd.erase i) base hb
    have same : ∀ y ∈ ys, ∀ u ∈ own i, y[u]?.getD false = w[u]?.getD false := by
      intro y hy u hu
      have lt := blk.inside i ii u hu
      have free : u ∉ (js.erase i).flatMap own := by
        intro h
        obtain ⟨j,hj,uj⟩ := mem_flatMap.mp h
        exact blk.apart j (smaller hj) i ii (nd.mem_erase_iff.mp hj).1 u hu uj
      rw [fix y hy u lt free, show base = splice n (own i) w seed from rfl, splice_at _ _ _ _ lt]
      exact ite_eq_left hu
    let two := fun x : Bits => [x, Cone.flip x a]
    refine ⟨ys.flatMap two, ?_, ?_, ?_, ?_⟩
    · have len' := (perm_cons_erase hi).length_eq
      rw [length_cons] at len'
      change (ys.flatMap (fun x => [x,Cone.flip x a])).length = _
      rw [double_len, len, len', Nat.pow_succ, Nat.mul_comm]
    · intro z hz
      obtain ⟨y,hy,mem⟩ := mem_flatMap.mp hz
      rcases mem_cons.mp mem with rfl | h
      · exact inc hy
      · rw [mem_singleton.mp h]
        exact flipped (inc hy) a
    · intro z hz u lt out
      obtain ⟨y,hy,mem⟩ := mem_flatMap.mp hz
      have other : u ∉ own i := fun h => out (mem_flatMap.mpr ⟨i,hi,h⟩)
      have free : u ∉ (js.erase i).flatMap own := by
        intro h
        obtain ⟨j,hj,uj⟩ := mem_flatMap.mp h
        exact out (mem_flatMap.mpr ⟨j,mem_of_mem_erase hj,uj⟩)
      have eq : y[u]?.getD false = seed[u]?.getD false := by
        rw [fix y hy u lt free, show base = splice n (own i) w seed from rfl, splice_at _ _ _ _ lt]
        exact ite_eq_right other
      rcases mem_cons.mp mem with rfl | h
      · exact eq
      · rw [mem_singleton.mp h,flip_other _ _ _ (by intro e; subst u; contradiction)]
        exact eq
    · apply pairwise_flatMap.mpr
      constructor
      · intro y hy
        have yy := inc hy
        have orig := goal.local_at i ii y yy w hw (same y hy)
        have after : f i (Cone.flip y a) = f i (Cone.flip w a) := by
          apply goal.local_at i ii _ (flipped yy a) _ (flipped hw a)
          intro u hu
          by_cases e : a = u
          · subst u
            have ly : a < y.length := by rw [(cube_mem n _).mp yy]; exact alt
            have lw : a < w.length := by rw [(cube_mem n _).mp hw]; exact alt
            rw [flip_get _ _ ly,flip_get _ _ lw,same y hy a ha]
          · rw [flip_other _ _ _ e,flip_other _ _ _ e,same y hy u hu]
        have cross : Conflict P js f y (Cone.flip y a) := by
          refine ⟨i,hi,?_,fun m => (invisible (unread i hi) y m).symm⟩
          rw [orig,after]
          exact Ne.symm changing
        simpa [two]
          using cross
      · apply pair.imp_of_mem
        intro x y hx hy clash u hu v hv
        obtain ⟨j,hj,diff,equal⟩ := clash
        have injs := mem_of_mem_erase hj
        have outside := blk.apart j (smaller hj) i ii (nd.mem_erase_iff.mp hj).1 a ha
        have stable : ∀ z ∈ ys, ∀ z' ∈ two z,
            f j z' = f j z ∧ ∀ m, eval (P.localD j) z' m = eval (P.localD j) z m := by
          intro z hz z' hz'
          rcases mem_cons.mp hz' with rfl | h
          · exact ⟨rfl,fun _ => rfl⟩
          · rw [mem_singleton.mp h]
            refine ⟨?_,invisible (unread j injs) z⟩
            apply goal.local_at j (smaller hj) _ (flipped (inc hz) a) _ (inc hz)
            intro p hp
            rw [flip_other _ _ _ (by intro e; subst p; contradiction)]
        have left := stable x hx u hu
        have right := stable y hy v hv
        refine ⟨j,injs,?_,fun m => ?_⟩
        · rw [left.1,right.1]
          exact diff
        · rw [left.2 m,right.2 m,equal m]

private theorem blocks_on {ids js : List V} {own : V → List Nat} {n : Nat}
    (blk : Blocks ids own n) (sub : js ⊆ ids) (nd : js.Nodup) :
    Blocks js own n :=
  ⟨nd,fun i hi => blk.distinct i (sub hi), fun i hi => blk.inside i (sub hi),
      fun i hi j hj => blk.apart i (sub hi) j (sub hj)⟩

private theorem targets_on {ids js : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (goal : Targets ids own n f) (sub : js ⊆ ids) :
    Targets js own n f :=
  ⟨fun i hi => goal.local_at i (sub hi), fun i hi => goal.sensitive i (sub hi)⟩

/-- The packing has pairwise distinct bank outputs whenever the bank
    and the private circuits solve all tasks on the full cube. -/
theorem peel_bound {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f) (peel : Peel P ids own) :
    ids.length ≤ P.out.length := by
  obtain ⟨ys,len,inc,_,pair⟩ :=
    packing blk goal peel ids.length ids (Nat.le_refl _) (fun _ h => h) blk.unique
      (List.replicate n false) (by simp [cube_mem])
  have nd : (ys.map (enc P)).Nodup := by
    rw [Nodup,pairwise_map]
    apply pair.imp_of_mem
    intro x y hx hy clash eq
    obtain ⟨i,hi,ne,same⟩ := clash
    apply ne
    rw [← ok x (inc hx) i hi, ← ok y (inc hy) i hi, eq, same (enc P y)]
  have sub : ys.map (enc P) ⊆ cube P.out.length := by
    intro m hm
    obtain ⟨x,_,rfl⟩ := mem_map.mp hm
    simp [cube_mem,enc,Bank.encode]
  have le := nd.length_le_of_subset sub
  rw [length_map,len,cube_length] at le
  exact Nat.le_of_not_gt fun gt =>
    Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) gt) le

private theorem final_member (R : V → V → Prop) (s js : List V)
    (pair : s.Pairwise R) (somewhere : ∃ i ∈ s, i ∈ js) :
    ∃ i ∈ s, i ∈ js ∧ ∀ j ∈ s, j ∈ js → j ≠ i → R j i := by
  induction s with
  | nil => simp at somewhere
  | cons a s ih =>
    obtain ⟨head,tail⟩ := pairwise_cons.mp pair
    by_cases h : ∃ i ∈ s, i ∈ js
    · obtain ⟨i,hi,injs,ok⟩ := ih tail h
      refine ⟨i,mem_cons_of_mem _ hi,injs,?_⟩
      intro j hj jjs ne
      rcases mem_cons.mp hj with rfl | p
      · exact head i hi
      · exact ok j p jjs ne
    · obtain ⟨i,hi,injs⟩ := somewhere
      have e := (mem_cons.mp hi).resolve_right (fun mem => h ⟨i,mem,injs⟩)
      subst i
      refine ⟨a,mem_cons_self ..,injs,?_⟩
      intro j hj jjs ne
      exact False.elim (h ⟨j,(mem_cons.mp hj).resolve_left ne,jjs⟩)

/-- A representative of each site is unread at that site and at every
    earlier site in s. The representatives are independent of the message. -/
theorem order_bound {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f) {rep : V → Nat} {s : List V}
    (sub : s ⊆ ids) (nd : s.Nodup)
    (hidden : ∀ i ∈ s, rep i ∈ own i ∧ ¬ Depends (P.localD i) (rep i))
    (ord : s.Pairwise (fun i j => ¬ Depends (P.localD i) (rep j))) :
    s.length ≤ P.out.length := by
  apply peel_bound (blocks_on blk sub nd) (targets_on goal sub)
    (show Correct P s n f from fun x hx i hi => ok x hx i (sub hi))
  intro js js_sub _ ne
  obtain ⟨j,hj⟩ := exists_mem_of_ne_nil _ ne
  obtain ⟨i,hi,injs,prev⟩ := final_member _ s js ord ⟨j,js_sub hj,hj⟩
  refine ⟨i,injs,(rep i),(hidden i hi).1,?_⟩
  intro v hv
  by_cases eq : v = i
  · subst v
    exact (hidden i hi).2
  · exact prev v (js_sub hv) hv eq

def Limited (P : Plan V) (own : V → List Nat) (i : V) :=
  (P.localD i).gates.length + 1 < (own i).length ∨
    (Uses P i ∧ (P.localD i).gates.length < (own i).length)

private theorem shorter (xs : List V) (g h : V → List Nat) (ne : xs ≠ [])
    (lt : ∀ i ∈ xs, (g i).length < (h i).length) :
    (xs.flatMap g).length < (xs.flatMap h).length := by
  cases xs with
  | nil => contradiction
  | cons i xs =>
    have head := lt i (by simp)
    have tail : (xs.flatMap g).length ≤ (xs.flatMap h).length := by
      rw [length_flatMap,length_flatMap]
      exact GateTuran.sum_mono _ _ _ fun j hj => Nat.le_of_lt (lt j (mem_cons_of_mem _ hj))
    rw [flatMap_cons,flatMap_cons,length_append,length_append]
    omega

theorem limited_peel {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    (blk : Blocks ids own n) (cheap : ∀ i ∈ ids, Limited P own i) :
    Peel P ids own := by
  intro js sub nd ne
  have part := blocks_on blk sub nd
  have distinct := flat_unique part own (fun _ _ => .refl _)
  let seen := fun j => (js.flatMap own).filter fun a => decide (Depends (P.localD j) a)
  have lt : (js.flatMap seen).length < (js.flatMap own).length := by
    apply shorter js seen own ne
    intro j hj
    have nd' : (seen j).Nodup := distinct.sublist filter_sublist
    have ess : ∀ a ∈ seen j, Depends (P.localD j) a :=
      fun _ ha => of_decide_eq_true (mem_filter.mp ha).2
    rcases cheap j (sub hj) with low | ⟨use,low⟩
    · exact Nat.lt_of_le_of_lt (Cone.bound _ _ nd' ess) low
    · exact Nat.lt_of_le_of_lt (Bank.private_bound _ _ nd' ess use) low
  have absent : ∃ a ∈ js.flatMap own, a ∉ js.flatMap seen := by
    apply Classical.byContradiction
    intro no
    have inc : js.flatMap own ⊆ js.flatMap seen := by
      intro a ha
      exact Classical.byContradiction (fun miss => no ⟨a,ha,miss⟩)
    exact Nat.not_le.mpr lt (distinct.length_le_of_subset inc)
  obtain ⟨a,ha,miss⟩ := absent
  obtain ⟨i,hi,mem⟩ := mem_flatMap.mp ha
  exact ⟨i,hi,a,mem,fun j hj d =>
    miss (mem_flatMap.mpr ⟨j,hj,mem_filter.mpr ⟨ha,decide_eq_true d⟩⟩)⟩

/-- Arbitrary disjoint essential Boolean tasks. Count the union of
    short decoders and those exactly at the n_i-1 threshold using advice. -/
theorem limited_bound {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f) :
    (ids.filter (fun i => decide (Limited P own i))).length ≤ P.out.length := by
  let js := ids.filter fun i => decide (Limited P own i)
  have sub : js ⊆ ids := filter_sublist.subset
  have part := blocks_on blk sub (blk.unique.sublist filter_sublist)
  exact peel_bound part (targets_on goal sub) (fun x hx i hi => ok x hx i (sub hi))
    (limited_peel part (fun _ hj => of_decide_eq_true (mem_filter.mp hj).2))

theorem small_bound {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f) :
    (ids.filter fun i => decide ((P.localD i).gates.length + 1 < (own i).length)).length
      ≤ P.out.length := by
  apply Nat.le_trans _ (limited_bound blk goal ok)
  apply Sharing.shrink
  intro i _ h
  exact decide_eq_true (show Limited P own i from .inl (of_decide_eq_true h))

theorem all_using_bound {P : Plan V} {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} (blk : Blocks ids own n) (goal : Targets ids own n f)
    (ok : Correct P ids n f)
    (use : ∀ i ∈ ids, Uses P i)
    (short : ∀ i ∈ ids, (P.localD i).gates.length < (own i).length) :
    ids.length ≤ P.out.length :=
  peel_bound blk goal ok (limited_peel blk (fun i hi => .inr ⟨use i hi, short i hi⟩))

end
end Essential
