import Slice.Balance

/-!
The conditional matching lemma for XOR restrictions.

A Piece is a Boolean summand evaluated on a linear projection from the
common parameter space. Each summand absorbs its own affine translation.
For any initial ordering, flag_balance gives two faithful sides. Rather
than requiring an order exchange as a premise, reverse_rank uses the third
difference to force a large projection in the reverse direction. This
gives an independent way to prove the rigidity of a neighboring pair.
Finally mates_remove proves that partners never conflict, and mates_match
constructs an actual partition into pairs by induction on list length.
-/

namespace Slice.Block
open scoped Classical
variable {m d k : Nat}

/-- Successive avoidance of the spans of zero, one and two binary vectors. -/
def Independent3 (u v w : Word d) : Prop :=
  u ≠ zero d ∧ v ≠ zero d ∧ v ≠ u ∧
    w ≠ zero d ∧ w ≠ u ∧ w ≠ v ∧ w ≠ xorWord u v

/-- All differences are tested on the *whole projection*. The linear map
    parametrizing the block need not be onto its ambient word space. -/
def ThirdAt (k : Nat) (b : Piece m) : Prop :=
  dimS (reach b []) ≤ k ∨
  ∀ u v w, reach b [] u → reach b [] v → reach b [] w → Independent3 u v w →
    ∃ x, deriv (mixed b.f u v) w (b.h x) = true

theorem escape_line {P : Word d → Prop} (hp : Sub P) (hd : 2 ≤ dimS P)
    (u : Word d) : ∃ v, P v ∧ v ≠ zero d ∧ v ≠ u := by
  apply Classical.byContradiction
  intro neg
  have h := dim_line hp u (by
    intro v hv
    by_cases vz : v = zero d
    · exact .inl vz
    · exact .inr (Classical.byContradiction (fun ne => neg ⟨v,hv,vz,ne⟩)))
  omega

theorem escape_plane {P : Word d → Prop} (hp : Sub P) (hd : 3 ≤ dimS P)
    (u v : Word d) : ∃ w, P w ∧ w ≠ zero d ∧ w ≠ u ∧ w ≠ v ∧ w ≠ xorWord u v := by
  apply Classical.byContradiction
  intro neg
  have h : sizeOfSet P ≤ 2^2 := by
    apply Nat.le_trans (m := total (fun x =>
      mark (zero d = x) + mark (u = x) + mark (v = x) + mark (xorWord u v = x)))
    · apply total_mono
      intro x
      by_cases hx : P x
      · have hh : x = zero d ∨ x = u ∨ x = v ∨ x = xorWord u v := by
          by_cases h1 : x = zero d
          · exact .inl h1
          by_cases h2 : x = u
          · exact .inr (.inl h2)
          by_cases h3 : x = v
          · exact .inr (.inr (.inl h3))
          exact .inr (.inr (.inr (Classical.byContradiction
            (fun ne => neg ⟨x,hx,h1,h2,h3,ne⟩))))
        rcases hh with e | e | e | e <;> subst x <;> simp [mark,hx] <;> omega
      · simp [mark,hx]
    · rw [total_add,total_add,total_add,singleton,singleton,singleton,singleton]
      decide
  rw [(dimS_spec hp).2] at h
  exact Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) (by omega))

theorem independent_reach (b : Piece m) (xs ys zs : List (Piece m))
    (hx : 1 ≤ dimS (reach b xs)) (hy : 2 ≤ dimS (reach b ys)) (hz : 3 ≤ dimS (reach b zs)) :
    ∃ u v w, vanish xs u ∧ vanish ys v ∧ vanish zs w ∧ Independent3 (b.h u) (b.h v) (b.h w) := by
  obtain ⟨_,⟨u,hu,rfl⟩,h1⟩ := dim_positive (reach_sub _ _) hx
  obtain ⟨_,⟨v,hv,rfl⟩,h2,h3⟩ := escape_line (reach_sub _ _) hy (b.h u)
  obtain ⟨_,⟨w,hw,rfl⟩,h4⟩ := escape_plane (reach_sub _ _) hz (b.h u) (b.h v)
  exact ⟨u,v,w,hu,hv,hw,h1,h2,h3,h4⟩

/-- No shared target block with three large projected spaces whose
    excluded coordinates cover the other occurrences. -/
theorem no_triple (b : Piece m) (bs xs ys zs : List (Piece m))
    (hf : flatOutput (b::bs)) (ht : ThirdAt k b)
    (hx : 1 ≤ dimS (reach b xs)) (hy : 2 ≤ dimS (reach b ys))
    (hz : 3 ≤ dimS (reach b zs)) (hk : k < dimS (reach b zs))
    (cover : ∀ a ∈ bs, a ∈ xs ∨ a ∈ ys ∨ a ∈ zs) : False := by
  have all (x : Word m) : reach b [] (b.h x) :=
    ⟨x,fun _ h => (List.not_mem_nil h).elim,rfl⟩
  rcases ht with h|h
  · have le := dim_subset (reach_sub b zs) (reach_sub b []) (by
      rintro _ ⟨x,_,rfl⟩
      exact all x)
    omega
  obtain ⟨u,v,w,hu,hv,hw,ind⟩ := independent_reach b xs ys zs hx hy hz
  obtain ⟨x,hx'⟩ := h _ _ _ (all u) (all v) (all w) ind
  rw [third_isolation b bs hf u v w x (by
    intro a ha
    rcases cover a ha with hh|hh|hh
    · exact .inl (hu a hh)
    · exact .inr (.inl (hv a hh))
    · exact .inr (.inr (hw a hh)))] at hx'
  contradiction

/-- The rank cost of imposing one more vanishing block c. -/
theorem reach_loss (b c : Piece m) (xs : List (Piece m)) :
    dimS (reach b xs) ≤ dimS (reach b (c::xs)) + dimS (reach c xs) := by
  have h := rank_step b xs
  have j := rank_step c xs
  have l := rank_step b (c::xs)
  have v := dim_subset (vanish_sub (b::c::xs)) (vanish_sub (b::xs))
    (fun u hu a ha => hu a (by simp at ha ⊢; exact ha.imp_right Or.inr))
  omega

/-- An alternative to the swap argument. Projecting the y-fiber
    nontrivially to b forces the x-fiber to have rank at least two at c.
    Otherwise imposing c=0 on the x-fiber leaves two independent b directions. -/
theorem reverse_rank (b c : Piece m) (bs xs ys : List (Piece m))
    (hf : flatOutput (b::c::bs)) (ht : ThirdAt k b)
    (hx : 3 ≤ dimS (reach b xs)) (hk : k < dimS (reach b xs))
    (hy : 1 ≤ dimS (reach b ys)) (cover : ∀ a ∈ bs, a ∈ xs ∨ a ∈ ys) :
    2 ≤ dimS (reach c xs) := by
  apply Nat.le_of_not_lt
  intro small
  have hl := reach_loss b c xs
  apply no_triple b (c::bs) ys (c::xs) xs hf ht hy (by omega) hx hk
  intro a ha
  rcases List.mem_cons.mp ha with ha|ha
  · exact .inr (.inl (List.mem_cons.mpr (.inl ha)))
  · rcases cover a ha with h|h
    · exact .inr (.inr h)
    · exact .inl h

theorem flat_swap (b c : Piece m) (bs : List (Piece m))
    (hf : flatOutput (b::c::bs)) : flatOutput (c::b::bs) := by
  have he : board (c::b::bs) = board (b::c::bs) := by
    funext x
    simp only [board]
    have bit : ∀ x y z : Bool, (x ^^ (y ^^ z)) = (y ^^ (x ^^ z)) := by decide
    exact bit _ _ _
  unfold flatOutput
  rw [he]
  exact hf

theorem dim_of_nonzero {P : Word d → Prop} (hp : Sub P) {r : Word d}
    (hr : P r) (nr : r ≠ zero d) : 1 ≤ dimS P := by
  have leak : 2 ≤ sizeOfSet P := by
    apply Nat.le_trans (m := total (fun v => mark (zero d = v) + mark (r = v)))
    · rw [total_add,singleton,singleton]; decide
    · apply total_mono
      intro v
      have h0 := hp.z
      by_cases er : r = v
      · subst v; simp [hr,Ne.symm nr,mark]
      by_cases ez : zero d = v
      · subst v; simp [h0,nr,mark]
      simp [mark,er,ez]
  rw [(dimS_spec hp).2] at leak
  apply Nat.le_of_not_lt
  intro low
  rw [show dimS P = 0 by omega] at leak
  omega

/-- The target's projection is injective on the source fiber, once it is
    nonzero. The source fiber is parametrized by the kernel of ys. -/
theorem neighbor_kernel (b c : Piece m) (bs xs ys : List (Piece m))
    (hf : flatOutput (b::c::bs)) (hb : ThirdAt k b) (hc : ThirdAt k c)
    (hx : 3 ≤ dimS (reach b xs)) (hk : k < dimS (reach b xs))
    (hy : 3 ≤ dimS (reach c ys)) (hl : k < dimS (reach c ys))
    (he : 1 ≤ dimS (reach b ys)) (cover : ∀ a ∈ bs, a ∈ xs ∨ a ∈ ys)
    (hu : faithful (c::ys)) : faithful (b::ys) := by
  have h := reverse_rank b c bs xs ys hf hb hx hk he cover
  intro z hz
  apply hu
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · apply Classical.byContradiction
    intro ne
    have one := dim_of_nonzero (reach_sub a (b::ys)) ⟨z,hz,rfl⟩ ne
    apply no_triple a (b::bs) (b::ys) xs ys (flat_swap b a bs hf) hc one h hy hl
    intro t ht
    rcases List.mem_cons.mp ht with ht|ht
    · exact .inl (List.mem_cons.mpr (.inl ht))
    · exact .inr (cover t ht)
  · exact hz _ (List.mem_cons.mpr (.inr ha))

/-- Two source occurrences c and a sharing target b are impossible. Here
    b::ys is the target side and c::a::xs is the source side. The two
    neighbor hypotheses give only positive rank, not independent vectors. -/
theorem no_common_neighbor (b c a : Piece m) (xs ys : List (Piece m))
    (hf : flatOutput (b::c::a::(xs++ys))) (hb : ThirdAt k b) (hc : ThirdAt k c)
    (h₁ : 3 ≤ dimS (reach b ys)) (h₂ : k < dimS (reach b ys))
    (h₃ : 3 ≤ dimS (reach c (a::xs))) (h₄ : k < dimS (reach c (a::xs)))
    (edge₁ : 0 < dimS (reach b (a::xs))) (edge₂ : 0 < dimS (reach b (c::xs))) :
    False := by
  have cover (t) (ht : t ∈ a::(xs++ys)) : t ∈ a::xs ∨ t ∈ ys := by
    simpa only [List.mem_cons,List.mem_append,or_assoc] using ht
  have rev := reverse_rank b c _ ys (a::xs) hf hb h₁ h₂ edge₁
    (fun t ht => (cover t ht).symm)
  have large := reverse_rank c b _ (a::xs) ys (flat_swap b c _ hf) hc h₃ h₄
    (by omega) cover
  apply no_triple b (c::a::(xs++ys)) (c::xs) (a::xs) ys hf hb edge₂ large h₁ h₂
  intro t ht
  simp only [List.mem_cons,List.mem_append] at ht ⊢
  rcases ht with h|h|h|h <;> simp [h]

variable {q e : Nat}

theorem vanish_perm {xs ys : List (Piece m)} (p : xs.Perm ys) :
    vanish xs = vanish ys := by
  funext u
  simp only [vanish, p.mem_iff]

theorem faithful_perm {xs ys : List (Piece m)} (p : xs.Perm ys) :
    faithful xs → faithful ys := by
  unfold faithful
  rw [vanish_perm p]
  exact id

theorem board_perm {xs ys : List (Piece m)} (p : xs.Perm ys) :
    board xs = board ys := by
  induction p with
  | nil => rfl
  | cons b _ ih => funext x; simp [board,ih]
  | swap b c bs =>
    funext x
    simp only [board]
    have bit : ∀ x y z : Bool, (x ^^ (y ^^ z)) = (y ^^ (x ^^ z)) := by decide
    exact bit _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem output_perm {xs ys : List (Piece m)} (p : xs.Perm ys) :
    flatOutput xs → flatOutput ys := by
  unfold flatOutput
  rw [board_perm p]
  exact id

theorem narrow (b : Piece m) (xs : List (Piece m))
    (h : dimS (reach b xs) = 0) (u : Word m) (hu : vanish xs u) :
    b.h u = zero b.d := by
  apply Classical.byContradiction
  intro ne
  have := dim_of_nonzero (reach_sub b xs) ⟨u,hu,rfl⟩ ne
  omega

/-- Split a pure order into the right- and left-positive subsequences.
    The first determines the suffix given its prefix. The second determines
    the suffix on its own. -/
theorem pure_split (pre xs : List (Piece m)) (h : pureOrder pre xs) :
    ∃ I J, xs.Perm (I++J) ∧
      (∀ u, vanish pre u → vanish I u → vanish xs u) ∧
      (∀ u, vanish J u → vanish xs u) := by
  induction xs generalizing pre with
  | nil => exact ⟨[],[],.rfl,fun _ _ hv => hv,fun _ hv => hv⟩
  | cons b xs ih =>
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨I,J,p,li,lj⟩ := ih (pre++[b]) h₂
    have ext (u) (hp : vanish pre u) (hb : b.h u = zero b.d) : vanish (pre++[b]) u := by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hp a ha
      · simp at ha; subst a; exact hb
    rcases h₁ with ⟨_,hr⟩|⟨_,hl⟩
    · refine ⟨I,b::J,(p.cons b).trans List.perm_middle.symm,?_,?_⟩
      · intro u hp hu a ha
        have hb := narrow b pre hr u hp
        rcases List.mem_cons.mp ha with h|h
        · subst a; exact hb
        · exact li u (ext u hp hb) hu a h
      · intro u hu a ha
        rcases List.mem_cons.mp ha with h|h
        · exact hu a (by simp [h])
        · exact lj u (fun t ht => hu t (by simp [ht])) a h
    · refine ⟨b::I,J,p.cons b,?_,?_⟩
      · intro u hp hu a ha
        rcases List.mem_cons.mp ha with h|h
        · exact hu a (by simp [h])
        · exact li u (ext u hp (hu b (by simp))) (fun t ht => hu t (by simp [ht])) a h
      · intro u hu a ha
        rcases List.mem_cons.mp ha with h|h
        · subst a; exact narrow b xs hl u (lj u hu)
        · exact lj u hu a h

theorem width_bound (xs : List (Piece m)) (hw : ∀ b ∈ xs, b.d = b.units*q) :
    m ≤ dimS (vanish xs) + unitCount xs * q := by
  induction xs with
  | nil =>
    have h : vanish ([] : List (Piece m)) = (fun _ => True) := by funext x; simp [vanish]
    simp [h,dimS,sizeOfSet,mark,total_const,Nat.log2_two_pow,unitCount]
  | cons b xs ih =>
    have h := ih (fun a ha => hw a (by simp [ha]))
    have z := rank_step b xs
    have l := (dimS_spec (reach_sub b xs)).1
    have e := hw b (by simp)
    rw [show unitCount (b::xs) = b.units + unitCount xs by simp [unitCount],Nat.add_mul]
    omega

theorem faithful_dim (xs : List (Piece m)) (h : faithful xs) : dimS (vanish xs) = 0 := by
  have eq : vanish xs = (fun x => zero m = x) := by
    funext x
    exact propext ⟨fun hx => (h _ hx).symm,fun h' => h' ▸ (vanish_sub xs).z⟩
  have size : sizeOfSet (vanish xs) = 1 := by rw [eq]; exact singleton _
  rw [dimS,size]
  rfl

theorem unit_perm {xs ys : List (Piece m)} (p : xs.Perm ys) :
    unitCount xs = unitCount ys := by
  induction p with
  | nil => rfl
  | cons b _ ih => simp [unitCount] at ih ⊢; exact ih
  | swap b c bs => simp [unitCount]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- Each side of a pure partition has width m+e if the parameter space
    has dimension m and the total width is 2(m+e). -/
structure Side (q k e : Nat) (xs : List (Piece m)) : Prop where
  reg : ∀ b ∈ xs, 0 < b.units ∧ b.d = b.units*q ∧ ThirdAt k b
  inj : faithful xs
  eqw : unitCount xs * q = m+e

theorem side_perm {xs ys : List (Piece m)} (p : xs.Perm ys) (h : Side q k e xs) :
    Side q k e ys :=
  ⟨fun b hb => h.reg b (p.mem_iff.mpr hb), faithful_perm p h.inj, (congrArg
    (fun x => x*q) (unit_perm p).symm).trans h.eqw⟩

theorem side_rank (b : Piece m) (xs : List (Piece m)) (h : Side q k e (b::xs)) :
    b.d ≤ dimS (reach b xs) + e := by
  have hu := h.eqw
  rw [show unitCount (b::xs) = b.units + unitCount xs by simp [unitCount],Nat.add_mul] at hu
  have w := (h.reg b (by simp)).2.1
  have ht := width_bound (q:=q) xs (fun a ha => (h.reg a (by simp [ha])).2.1)
  have hl := rank_step b xs
  have hz := faithful_dim _ h.inj
  omega

theorem side_large (b : Piece m) (xs : List (Piece m)) (h : Side q k e (b::xs))
    (hk : 2 ≤ k) (he : k+e < q) :
    3 ≤ dimS (reach b xs) ∧ k < dimS (reach b xs) ∧ ThirdAt k b := by
  have hz := side_rank _ _ h
  obtain ⟨hp,hw,ht⟩ := h.reg b (by simp)
  have hq := Nat.mul_le_mul_right q hp
  rw [Nat.one_mul] at hq
  exact ⟨by omega,by omega,ht⟩

theorem pure_sides (b : Piece m) (xs : List (Piece m))
    (hp : pureOrder [] (b::xs)) (hi : faithful (b::xs))
    (hw : ∀ a ∈ b::xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a)
    (hm : unitCount (b::xs) * q = 2 * (m+e)) (he : e < q) (even : unitCount (b::xs) % 2 = 0) :
    ∃ I J, xs.Perm (I++J) ∧ Side q k e (b::I) ∧ Side q k e J := by
  obtain ⟨h,h'⟩ := hp
  have hr : dimS (reach b xs) = 0 := by
    rcases h with ⟨pos,zero'⟩|⟨_,done⟩
    · obtain ⟨_,⟨u,_,rfl⟩,ne⟩ := dim_positive (reach_sub b xs) pos
      exact False.elim (ne (narrow b [] zero' u (fun t ht => (List.not_mem_nil ht).elim)))
    · exact done
  obtain ⟨I,J,p,li,lj⟩ := pure_split [b] xs h'
  have fl : faithful (b::I) := by
    intro u hu
    apply hi
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · exact hu a (by simp [h])
    · exact li u (fun t ht => hu t (by simp at ht; simp [ht]))
        (fun t ht => hu t (by simp [ht])) a h
  have fr : faithful J := by
    intro u hu
    apply hi
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a; exact narrow b xs hr u (lj u hu)
    · exact lj u hu a h
  rw [unit_perm (p.cons b)] at hm
  have wu : unitCount (b::(I++J)) = unitCount (b::I) + unitCount J := by
    simp [unitCount,List.sum_append,Nat.add_assoc]
  rw [wu,Nat.add_mul] at hm
  have left (a) (ha : a ∈ b::I) := hw a ((p.cons b).mem_iff.mpr (by
    rcases List.mem_cons.mp ha with h|h <;> simp [h]))
  have right (a) (ha : a ∈ J) := hw a ((p.cons b).mem_iff.mpr (by simp [ha]))
  have h₁ := width_bound (q:=q) (b::I) (fun a ha => (left a ha).2.1)
  have h₂ := width_bound (q:=q) J (fun a ha => (right a ha).2.1)
  rw [faithful_dim _ fl,Nat.zero_add] at h₁
  rw [faithful_dim _ fr,Nat.zero_add] at h₂
  rw [unit_perm (p.cons b),wu] at even
  have evenU : unitCount (b::I) = unitCount J := by
    rcases Nat.lt_trichotomy (unitCount (b::I)) (unitCount J) with h|h|h
    · have l := Nat.mul_le_mul_right q (show unitCount (b::I)+2 ≤ unitCount J by omega)
      rw [Nat.add_mul] at l
      omega
    · exact h
    · have l := Nat.mul_le_mul_right q (show unitCount J+2 ≤ unitCount (b::I) by omega)
      rw [Nat.add_mul] at l
      omega
  rw [evenU] at hm
  exact ⟨I,J,p,⟨left,fl,by rw [evenU];omega⟩,⟨right,fr,by omega⟩⟩

/-- Pair certificate with both restrictions parametrized by the same
    subspace. Other occurrences vanish on that subspace. -/
structure PairFlat (b c : Piece m) (rest : List (Piece m)) (e : Nat) : Prop where
  width : b.d = c.d
  large : b.d ≤ dimS (vanish rest) + e
  single₁ : faithful (b::rest)
  single₂ : faithful (c::rest)
  affine : ∀ u v, vanish rest u → vanish rest v → ∀ x,
    mixed b.f (b.h u) (b.h v) (b.h x) = mixed c.f (c.h u) (c.h v) (c.h x)

theorem pair_mixed (b c : Piece m) (rest : List (Piece m))
    (hf : flatOutput (b::c::rest)) (u v : Word m) (hu : vanish rest u) (_hv : vanish rest v)
    (x : Word m) :
    mixed b.f (b.h u) (b.h v) (b.h x) = mixed c.f (c.h u) (c.h v) (c.h x) := by
  have h := hf u v x
  rw [show b::c::rest=[b]++([c]++rest) from rfl,mixed_append,mixed_append,
      mixed_vanish rest (Or.inl hu),mixed_project,mixed_project] at h
  simpa using h

theorem side_neighbor (b : Piece m) (xs ys : List (Piece m))
    (hx : Side q k e (b::xs)) (hy : Side q k e ys)
    (hk : 2 ≤ k) (he : k+e < q) :
    ∃ c zs, ys.Perm (c::zs) ∧ 0 < dimS (reach c xs) := by
  obtain ⟨h,_,_⟩ := side_large _ _ hx hk he
  obtain ⟨_,⟨u,hu,rfl⟩,hn⟩ := dim_positive (reach_sub b xs) (by omega)
  have hv : ¬vanish ys u := fun hv => hn (by rw [hy.inj u hv, b.lin.z])
  have get : ∃ c ∈ ys, c.h u ≠ zero c.d := by
    apply Classical.byContradiction
    exact fun h => hv fun c hc => Classical.byContradiction (fun ne => h ⟨c,hc,ne⟩)
  obtain ⟨c,hc,ne⟩ := get
  obtain ⟨us,vs,rfl⟩ := List.mem_iff_append.mp hc
  exact ⟨c,us++vs,List.perm_middle,dim_of_nonzero (reach_sub c xs) ⟨u,hu,rfl⟩ ne⟩

theorem neighbor_pair (b c : Piece m) (xs ys : List (Piece m))
    (hx : Side q k e (b::xs)) (hy : Side q k e (c::ys))
    (hf : flatOutput (b::c::(xs++ys)))
    (hk : 2 ≤ k) (he : k+e < q) (hc : 0 < dimS (reach c xs)) :
    PairFlat b c (xs++ys) e := by
  obtain ⟨h₁,h₂,hb'⟩ := side_large _ _ hx hk he
  obtain ⟨h₃,h₄,hc'⟩ := side_large _ _ hy hk he
  have cv (a) (ha : a ∈ xs++ys) := List.mem_append.mp ha
  have cs (a) (ha : a ∈ xs++ys) := (cv a ha).symm
  have f := flat_swap b c _ hf
  have hb := reverse_rank c b _ ys xs f hc' h₃ h₄ hc cs
  have ix := neighbor_kernel c b _ ys xs f hc' hb' h₃ h₄ h₁ h₂ hc cs hx.inj
  have iy := neighbor_kernel b c _ xs ys hf hb' hc' h₁ h₂ h₃ h₄ (by omega) cv hy.inj
  have bound (a t : Piece m) (ws : List (Piece m)) (hh : Side q k e (a::ws))
      (hj : faithful (t::ws)) (ut : t.d = t.units*q) : a.units ≤ t.units := by
    have ht := rank_step t ws
    have ha := rank_step a ws
    have lo := side_rank _ _ hh
    rw [faithful_dim _ hj] at ht
    have ua := (hh.reg a (by simp)).2.1
    have hi := (dimS_spec (reach_sub t ws)).1
    apply Nat.le_of_not_lt
    intro lt
    have d := Nat.mul_le_mul_right q (show t.units+1 ≤ a.units by omega)
    rw [Nat.add_mul,Nat.one_mul] at d
    omega
  have eb := (hx.reg b (by simp)).2.1
  have ec := (hy.reg c (by simp)).2.1
  have eql := Nat.le_antisymm (bound _ _ _ hx ix ec) (bound _ _ _ hy iy eb)
  have ez : vanish (xs++ys) = vanish xs := by
    funext u
    apply propext
    constructor
    · exact fun hu a ha => hu a (by simp [ha])
    intro hu a ha
    rcases List.mem_append.mp ha with h|h
    · exact hu a h
    apply Classical.byContradiction
    intro ne
    obtain ⟨us,vs,hys⟩ := List.mem_iff_append.mp h
    have pp : ys.Perm (a::(us++vs)) := by rw [hys]; exact List.perm_middle
    have py := side_perm (pp.cons c) hy
    have pe := output_perm ((pp.append_left xs).trans List.perm_middle |>.cons c |>.cons b) hf
    have p := side_large c _ py hk he
    apply no_common_neighbor b c a (us++vs) xs
      (output_perm (List.perm_append_comm.cons a |>.cons c |>.cons b) pe)
      hb' p.2.2 h₁ h₂ p.1 p.2.1 (by
        unfold reach
        rw [← vanish_perm pp]
        exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hb)
    have edgeA := dim_of_nonzero (reach_sub a xs) (r:=a.h u) ⟨u,hu,rfl⟩ ne
    have f' := output_perm (List.Perm.swap a c (xs++(us++vs)) |>.cons b) pe
    have pa := side_perm (List.Perm.swap a c (us++vs)) py
    obtain ⟨ha',ha'',ht⟩ := side_large _ _ pa hk he
    have pf := flat_swap b a _ f'
    have ff : flatOutput (a::b::(xs++c::(us++vs))) :=
      output_perm (List.perm_middle.symm.cons b |>.cons a) pf
    have hq := reverse_rank a b _ (c::(us++vs)) xs ff ht ha' ha'' edgeA
      (fun z hz => (List.mem_append.mp hz).symm)
    omega
  have growF (a : Piece m) (hh : faithful (a::xs)) : faithful (a::(xs++ys)) := by
    intro u hu
    exact hh u (fun t ht => hu t (by rcases List.mem_cons.mp ht with h|h <;> simp [h]))
  have size : b.d ≤ dimS (vanish (xs++ys)) + e := by
    rw [ez]
    have lo := side_rank _ _ hx
    have re := rank_step b xs
    omega
  exact ⟨by rw [eb,ec,eql],size,growF b hx.inj,growF c ix,pair_mixed b c _ hf⟩

theorem pair_at_head (b : Piece m) (xs : List (Piece m))
    (hp : pureOrder [] (b::xs)) (hi : faithful (b::xs)) (hf : flatOutput (b::xs))
    (hw : ∀ a ∈ b::xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a)
    (hm : unitCount (b::xs) * q = 2 * (m+e)) (even : unitCount (b::xs) % 2 = 0)
    (hk : 2 ≤ k) (he : k+e < q) :
    ∃ c ys, xs.Perm (c::ys) ∧ PairFlat b c ys e := by
  obtain ⟨I,J,p,hI,hJ⟩ := pure_sides b xs hp hi hw hm (by omega) even
  obtain ⟨c,zs,pc,hc⟩ := side_neighbor _ _ _ hI hJ hk he
  have pt : xs.Perm (c::(I++zs)) := p.trans ((pc.append_left I).trans List.perm_middle)
  exact ⟨c,I++zs,pt,neighbor_pair _ _ _ _ hI (side_perm pc hJ)
    (output_perm (pt.cons b) hf) hk he hc⟩

theorem pair_perm {b c : Piece m} {xs ys : List (Piece m)}
    (p : xs.Perm ys) (h : PairFlat b c xs e) : PairFlat b c ys e := by
  refine ⟨h.width,by rw [← vanish_perm p]; exact h.large,
    faithful_perm (p.cons b) h.single₁,faithful_perm (p.cons c) h.single₂,?_⟩
  rw [← vanish_perm p]
  exact h.affine

theorem pair_swap {b c : Piece m} {xs : List (Piece m)}
    (h : PairFlat b c xs e) : PairFlat c b xs e :=
  ⟨h.width.symm,by rw [← h.width];exact h.large,h.single₂,h.single₁,
    fun u v hu hv x => (h.affine u v hu hv x).symm⟩

theorem pair_rank {b c : Piece m} {xs : List (Piece m)}
    (h : PairFlat b c xs e) : b.d ≤ dimS (reach b xs) + e := by
  have ha := rank_step b xs
  rw [faithful_dim _ h.single₁] at ha
  have := h.large
  omega

/-- Two different appearances cannot both partner the same block,
    even when some pieces of the list have identical data. -/
theorem exclusive (a b c : Piece m) (rs : List (Piece m))
    (hf : flatOutput (a::b::c::rs))
    (h₁ : PairFlat a b (c::rs) e) (h₂ : PairFlat a c (b::rs) e)
    (ht : ThirdAt k a) (hk : 2 ≤ k) (hd : k+e < a.d) : False := by
  have x := pair_rank h₁
  have y := pair_rank h₂
  apply no_triple a (b::c::rs) (b::rs) (c::rs) (c::rs) hf ht
    (by omega) (by omega) (by omega) (by omega)
  intro t ht'
  rcases List.mem_cons.mp ht' with h|h
  · exact .inl (by simp [h])
  · exact .inr (.inl h)

/-- Each occurrence still has a mate among the remaining occurrences. -/
def Mates (e : Nat) (xs done : List (Piece m)) :=
  ∀ a rs, xs.Perm (a::rs) → ∃ b zs, rs.Perm (b::zs) ∧ PairFlat a b (zs++done) e

theorem mates_remove (a b : Piece m) (xs done : List (Piece m))
    (hf : flatOutput (a::b::(xs++done)))
    (hw : ∀ t ∈ a::b::xs, ThirdAt k t ∧ k+e < t.d)
    (hk : 2 ≤ k) (h : Mates e (a::b::xs) done)
    (hab : PairFlat a b (xs++done) e) : Mates e xs (a::b::done) := by
  intro c rs p
  have pp : (a::b::xs).Perm (c::a::b::rs) :=
    ((p.cons b).cons a).trans ((List.Perm.swap c b rs |>.cons a).trans
      (List.Perm.swap c a (b::rs)))
  obtain ⟨d,w,pw,hw'⟩ := h c _ pp
  have f := output_perm (((p.append_right done).cons b).cons a) hf
  have h₁ := pair_perm (p.append_right done) hab
  have hd : d ∈ a::b::rs := pw.mem_iff.mpr (by simp)
  rcases List.mem_cons.mp hd with da|dbr
  · subst d
    have e' := pair_swap (pair_perm (pw.cons_inv.symm.append_right done) hw')
    have ha := hw a (by simp)
    exact False.elim (exclusive a b c _ f h₁ e' ha.1 hk ha.2)
  rcases List.mem_cons.mp dbr with db|dr
  · subst d
    have wp := (List.Perm.swap a b rs).trans pw
    have e' := pair_swap (pair_perm (wp.cons_inv.symm.append_right done) hw')
    have hb := hw b (by simp)
    exact False.elim (exclusive b a c _ (flat_swap a b _ f) (pair_swap h₁) e' hb.1 hk hb.2)
  obtain ⟨us,vs,eq⟩ := List.mem_iff_append.mp dr
  have pm : rs.Perm (d::(us++vs)) := by rw [eq];exact List.perm_middle
  have px : (a::b::rs).Perm (d::a::b::(us++vs)) :=
    ((pm.cons b).cons a).trans ((List.Perm.swap d b (us++vs) |>.cons a).trans
      (List.Perm.swap d a (b::(us++vs))))
  have pt : w.Perm (a::b::(us++vs)) := (pw.symm.trans px).cons_inv
  have py : (w++done).Perm ((us++vs)++a::b::done) := by
    apply (pt.append_right done).trans
    exact (List.perm_middle.symm.cons a).trans List.perm_middle.symm
  exact ⟨d,us++vs,pm,pair_perm py hw'⟩

def Matching (e : Nat) (xs : List (Piece m)) : Prop :=
  ∃ pairs : List (Piece m × Piece m),
    xs.Perm (pairs.flatMap fun p => [p.1,p.2]) ∧
    ∀ p ∈ pairs, ∃ rest, xs.Perm (p.1::p.2::rest) ∧ PairFlat p.1 p.2 rest e

theorem mates_match (xs done : List (Piece m))
    (hf : flatOutput (xs++done)) (hw : ∀ t ∈ xs, ThirdAt k t ∧ k+e < t.d)
    (hk : 2 ≤ k) (h : Mates e xs done) :
    ∃ pairs : List (Piece m × Piece m),
      xs.Perm (pairs.flatMap fun p => [p.1,p.2]) ∧
      ∀ p ∈ pairs, ∃ rest, (xs++done).Perm (p.1::p.2::rest) ∧ PairFlat p.1 p.2 rest e := by
  cases xs with
  | nil => exact ⟨[],.rfl,fun _ hu => (List.not_mem_nil hu).elim⟩
  | cons a xs =>
    obtain ⟨b,zs,p,hp⟩ := h a xs .rfl
    have pp : (a::xs).Perm (a::b::zs) := p.cons a
    have hp' := pp.append_right done
    have new := mates_remove a b zs done (output_perm hp' hf)
      (fun t ht => hw t (pp.mem_iff.mpr ht)) hk (fun t rs u => h t rs (pp.trans u)) hp
    have pt : ((a::xs)++done).Perm (zs++a::b::done) := by
      apply hp'.trans
      exact (List.perm_middle.symm.cons a).trans List.perm_middle.symm
    obtain ⟨ps,perm,good⟩ := mates_match zs (a::b::done) (output_perm pt hf)
      (fun t ht => hw t (pp.mem_iff.mpr (by simp [ht]))) hk new
    refine ⟨(a,b)::ps,pp.trans ((perm.cons b).cons a),?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨zs++done,hp',hp⟩
    · obtain ⟨rest,pr,pa⟩ := good r hr
      exact ⟨rest,pt.trans pr,pa⟩
termination_by xs.length
decreasing_by
  subst_vars
  have hp := p.length_eq
  simp at hp ⊢
  omega

theorem third_implies_strong (b : Piece m) (hk : 2 ≤ k)
    (ht : ThirdAt k b) : StrongAt k b := by
  by_cases small : dimS (reach b []) ≤ k
  · exact Or.inl small
  apply Or.inr
  intro u v hu hv un vn ne
  obtain ⟨w,hw,hx⟩ := escape_plane (reach_sub b []) (by omega) u v
  obtain ⟨x,ht'⟩ := ht.resolve_left small u v w hu hv hw ⟨un,vn,Ne.symm ne,hx⟩
  obtain ⟨y,_,rfl⟩ := hw
  by_cases h : mixed b.f u v (b.h x) = true
  · exact ⟨x,h⟩
  · refine ⟨xorWord x y,?_⟩
    rw [b.lin.add]
    simpa [deriv,h] using ht'

/-- Conditional matching theorem for general linear parametrizations.
    k is h-1 and the input has total width 2(m+e). Only projected third
    differences are assumed, since they imply the second-difference test.
    The conclusion pairs occurrences, including repeated equal pieces. -/
theorem near_matching (xs : List (Piece m)) (hf : flatOutput xs) (hi : faithful xs)
    (hk : 2 ≤ k) (he : e+2*k < q)
    (hw : ∀ a ∈ xs, 0 < a.units ∧ a.d = a.units*q ∧ ThirdAt k a)
    (hm : unitCount xs * q = 2 * (m+e)) (even : unitCount xs % 2 = 0) :
    Matching e xs := by
  have ha : Mates e xs [] := by
    intro b rs p
    have h' (a) (ha : a ∈ b::rs) := hw a (p.mem_iff.mpr ha)
    have f := output_perm p hf
    have g := faithful_perm p hi
    rw [unit_perm p] at hm even
    have hq := flag_balance (q:=q) (k:=k) _ f g (by omega) (by omega)
      (fun t ht => ⟨(h' t ht).1,(h' t ht).2.1,third_implies_strong _ hk (h' t ht).2.2⟩)
    have hp := (hq.2.2 even (by omega)).1
    simpa only [List.append_nil] using pair_at_head b rs hp g f h' hm even hk (by omega)
  have hl (t) (ht : t ∈ xs) : ThirdAt k t ∧ k+e < t.d := by
    obtain ⟨hu,hd,hh⟩ := hw t ht
    have h := Nat.mul_le_mul_right q hu
    rw [Nat.one_mul] at h
    exact ⟨hh,by omega⟩
  unfold Matching
  simpa only [List.append_nil] using mates_match xs [] (by simpa) hl hk ha

/-- Both maps from the common subspace are injections to their images.
    The XOR of their two outputs has zero second differences there.
    The same conclusions apply on any coset using a translated base point. -/
theorem pair_restrictions {b c : Piece m} {rest : List (Piece m)}
    (p : PairFlat b c rest e) :
    b.d = c.d ∧ Sub (vanish rest) ∧ b.d ≤ dimS (vanish rest) + e ∧
    (∀ u v, vanish rest u → vanish rest v → b.h u = b.h v → u = v) ∧
    (∀ u v, vanish rest u → vanish rest v → c.h u = c.h v → u = v) ∧
    (∀ u v, vanish rest u → vanish rest v → ∀ x,
      mixed (board [b,c]) u v x = false) := by
  have inj (a : Piece m) (ha : faithful (a::rest)) (u v : Word m)
      (hu : vanish rest u) (hv : vanish rest v) (he : a.h u = a.h v) : u = v := by
    apply (xor_zero _ _).mp
    apply ha
    intro z hz
    rcases List.mem_cons.mp hz with h|h
    · subst z
      rw [a.lin.add,he,selfAdd]
    · exact (vanish_sub rest).add hu hv z h
  refine ⟨p.width,vanish_sub rest,p.large,inj _ p.single₁,inj _ p.single₂,?_⟩
  intro u v hu hv x
  rw [show [b,c]=[b]++[c] from rfl,mixed_append, mixed_project,mixed_project,p.affine u v hu hv]
  simp

end Slice.Block
