import Slice.UpperIntrinsic

/-!
A least-projection witness cannot contain an occurrence admitting a
proper translated subflat of equal score with admissible slopes.
We cut the common parameter space and replace exactly the lost
dimensions by directions independent of the old pure directions.
-/
namespace Slice.Minimal
open Slice.Block Slice.Certificate Slice.SeedGuard Slice.UpperIntrinsic

variable {D m n d K : Nat} {f : Word D → Bool} {fixed : Bool}
  {b : Piece m} {bs : List (Piece m)}

/-- A unary condition on the restriction to one occurrence. -/
def Primitive (fixed : Bool) (b : Piece m) : Prop :=
  ∀ (x : Word b.d) (Q : Word b.d → Prop), reach b [] x → Block.Sub Q →
    (∀ y, Q y → reach b [] y) →
    weightOf (fun y => b.f (xorWord x y)) Q = weightOfCopy b →
    (fixed = true → ∀ v, Directions (fun y => b.f (xorWord x y)) Q v →
      b.f (xorWord x v) = b.f x) →
    dimS (reach b []) ≤ dimS Q

/-- Cutting a parameter space by a subspace of a projection costs
    precisely the codimension inside that projection. -/
theorem cut_dim {Q : Word b.d → Prop} (hq : Block.Sub Q)
    (inc : ∀ y, Q y → reach b [] y) :
    dimS (fun x => Q (b.h x)) + (dimS (reach b []) - dimS Q) = m := by
  have shr := rank_nullity (sub_pre hq b.lin) b.lin
  have old := rank_nullity (all_sub m) b.lin
  have kernel : trim (fun x => Q (b.h x)) b.h = trim (all m) b.h := by
    funext x
    exact propext ⟨fun h => ⟨trivial,h.2⟩,fun h => ⟨by change Q (b.h x); rw [h.2]; exact hq.z,h.2⟩⟩
  have image : project (fun x => Q (b.h x)) b.h = Q := by
    funext y
    apply propext
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      obtain ⟨x,_,rfl⟩ := inc y hy
      exact ⟨x,hy,rfl⟩
  have full : project (all m) b.h = reach b [] := by
    funext y
    simp [project,all,reach,vanish]
  rw [kernel,image] at shr
  rw [full,all_dim] at old
  have := dim_subset hq (reach_sub b []) inc
  omega

/-- Restoring the lost dimensions. The new internal directions only
    have to be independent modulo the old pure space. Neither subspace
    needs to contain the other. -/
theorem replacement {Q J : Word b.d → Prop}
    (hq : Block.Sub Q) (inc : ∀ y, Q y → reach b [] y) (hj : Block.Sub J)
    (balance : dimS (reach b []) + dimS (reach b bs) ≤ dimS Q + dimS J)
    (faith : faithful (b::bs)) :
    ∃ (U : Word m → Word m) (V : Word m → Word b.d),
      Lin U ∧ Lin V ∧ (∀ z, Q (b.h (U z))) ∧ (∀ z, J (V z)) ∧
      ∀ z, vanish bs (U z) → xorWord (b.h (U z)) (V z) = zero b.d → z = zero m := by
  let t := dimS (reach b []) - dimS Q
  have small := dim_subset hq (reach_sub b []) inc
  obtain ⟨r,u,hu,rank,inj,cover⟩ := Section.basis (sub_pre hq b.lin)
  have size : r+t=m := by rw [rank]; exact cut_dim hq inc
  obtain ⟨v,hv,inside,free⟩ := Section.partial_section (reach_sub b bs) hj t
    (by unfold t; omega)
  suffices ∀ N, N = r+t → ∃ (U : Word N → Word m) (V : Word N → Word b.d),
      Lin U ∧ Lin V ∧ (∀ z, Q (b.h (U z))) ∧ (∀ z, J (V z)) ∧
      ∀ z, vanish bs (U z) → xorWord (b.h (U z)) (V z) = zero b.d → z = zero N
    from this m size.symm
  rintro _ rfl
  refine ⟨fun z => u (back t z),fun z => v (front r t z),
    Realize.compose (Realize.back_lin r t) hu,Realize.compose (Realize.front_lin r t) hv,
    fun z => (cover _).mpr ⟨back t z,rfl⟩,fun z => inside _,?_⟩
  intro z hz eq
  have e := (xor_zero _ _).mp eq
  dsimp only at e
  have hf : front r t z = zero t := free _ ⟨u (back t z),hz,e.symm⟩
  have hb : b.h (u (back t z)) = zero b.d := by rw [e,hf,hv.z]
  apply Realize.joint_zero z hf
  apply inj
  apply faith
  intro c hc
  rcases List.mem_cons.mp hc with rfl | mem
  · exact hb
  · exact hz c mem

/-- Change the anchor and replace the projection by a new linear map. -/
def changeMap (b : Piece m) (t : Word m) {L : Word n → Word b.d} (lin : Lin L) : Piece n :=
  ⟨b.d,b.units,L,fun y => b.f (xorWord (b.h t) y),lin⟩

theorem change_copy (hb : Copy f b) (t : Word m) {L : Word n → Word b.d} (lin : Lin L) :
    Copy f (changeMap b t lin) := by
  obtain ⟨u,lu,x,rfl⟩ := hb
  refine ⟨L,lin,xorWord x (u t),?_⟩
  simp only [changeMap,assoc]

def restrictMap (t : Word m) {U : Word n → Word m} (lin : Lin U) (c : Piece m) :=
  changeMap c t (Realize.compose lin c.lin)

theorem restrict_board (t : Word m) {U : Word n → Word m} (lin : Lin U)
    (bs : List (Piece m)) (z : Word n) :
    board (bs.map (restrictMap t lin)) z = board bs (xorWord t (U z)) := by
  induction bs with
  | nil => rfl
  | cons c bs ih =>
    simp only [List.map_cons,board,ih,c.lin.add,restrictMap,changeMap]

theorem restrict_sum (t : Word m) {U : Word n → Word m} (lin : Lin U)
    (bs : List (Piece m)) :
    projectionSum (bs.map (restrictMap t lin)) ≤ projectionSum bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons c bs ih =>
    have le : TagScore.endpoint (restrictMap t lin c) ≤ TagScore.endpoint c := by
      apply dim_subset (reach_sub (restrictMap t lin c) []) (reach_sub c [])
      rintro _ ⟨z,_,rfl⟩
      exact ⟨U z,fun _ h => (List.not_mem_nil h).elim,rfl⟩
    unfold projectionSum at *
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add le ih

theorem flat_affine {A B F : Word m → Bool}
    (base : ∀ u v x, mixed A u v x = false)
    (linear : ∀ x y, B (xorWord x y) = (B x ^^ B y))
    (value : ∀ x, F x = (A x ^^ B x)) :
    ∀ u v x, mixed F u v x = false := by
  have d (u x) : deriv F u x = (deriv A u x ^^ B u) := by
    simp only [deriv,value,linear]
    have eq : ∀ a b c d : Bool, ((a ^^ (b ^^ c)) ^^ (d ^^ b)) = ((a ^^ d) ^^ c) := by decide
    exact eq _ _ _ _
  intro u v x
  unfold mixed deriv at base
  have bit : ∀ a b c : Bool, (a ^^ b) = false → ((a ^^ c) ^^ (b ^^ c)) = false := by decide
  change (deriv F u (xorWord x v) ^^ deriv F u x) = false
  rw [d,d]
  exact bit _ _ _ (base u v x)

theorem adjusted_output {U : Word n → Word m} {V : Word n → Word b.d}
    {Q : Word b.d → Prop} (t : Word m)
    (lu : Lin U) (lv : Lin V) (lw : Lin (fun z => xorWord (b.h (U z)) (V z)))
    (inQ : ∀ z, Q (b.h (U z)))
    (inJ : ∀ z, Directions (fun y => b.f (xorWord (b.h t) y)) Q (V z))
    (slope : fixed = true → ∀ v, Directions (fun y => b.f (xorWord (b.h t) y)) Q v →
      b.f (xorWord (b.h t) v) = b.f (b.h t))
    (hw : Witness f fixed (b::bs)) :
    let cs := changeMap b t lw :: bs.map (restrictMap t lu)
    flatOutput cs ∧ (fixed = true → ∀ x, board cs x = board cs (zero n)) := by
  intro cs
  let F := fun y => b.f (xorWord (b.h t) y)
  let B := fun z => F (V z) ^^ F (zero b.d)
  let A := fun z => board (b::bs) (xorWord t (U z))
  have add (x y) : B (xorWord x y) = (B x ^^ B y) := by
    have h : Diff F (V x) (V y) := (inJ y).2 _ (inJ x).1
    unfold Diff at h
    unfold B
    rw [lv.add,h]
    have eq : ∀ a b c : Bool, (((a ^^ b) ^^ c) ^^ c) = ((a ^^ c) ^^ (b ^^ c)) := by decide
    exact eq _ _ _
  have e (z) : board cs z = (A z ^^ B z) := by
    have diff : Diff F (b.h (U z)) (V z) := (inJ z).2 _ (inQ z)
    unfold Diff at diff
    unfold cs A B
    rw [board,restrict_board,board,b.lin.add]
    change (F (xorWord (b.h (U z)) (V z)) ^^ _) = ((F (b.h (U z)) ^^ _) ^^ _)
    rw [diff]
    have eq : ∀ a b c d : Bool, (((a ^^ b) ^^ c) ^^ d) = ((a ^^ d) ^^ (b ^^ c)) := by decide
    exact eq _ _ _ _
  constructor
  · apply flat_affine _ add e
    intro u v x
    simpa only [A,mixed,deriv,lu.add,assoc] using hw.2.2.1 (U u) (U v) (xorWord t (U x))
  · intro flag x
    have zeroB (y) : B y = false := by
      simp only [B,F,slope flag _ (inJ y),add0,Bool.xor_self]
    rw [e,e,zeroB,zeroB]
    unfold A
    rw [hw.2.2.2 flag,hw.2.2.2 flag (xorWord t (U (zero n)))]

/-- Construct the new joint witness itself. Its total projection cost
    drops by at least the codimension of the chosen subflat. Only the
    dimensions of the old pure space and the new slope space enter. -/
theorem shorten (hw : Witness f fixed (b::bs))
    {x : Word b.d} {Q : Word b.d → Prop}
    (hx : reach b [] x) (hq : Block.Sub Q) (inc : ∀ y, Q y → reach b [] y)
    (balance : dimS (reach b []) + dimS (reach b bs) ≤
      weightOf (fun y => b.f (xorWord x y)) Q)
    (slope : fixed = true → ∀ v, Directions (fun y => b.f (xorWord x y)) Q v →
      b.f (xorWord x v) = b.f x) :
    ∃ cs : List (Piece m), cs.length = (b::bs).length ∧ Witness f fixed cs ∧
      projectionSum cs ≤ dimS Q + projectionSum bs := by
  obtain ⟨t,_,rfl⟩ := hx
  obtain ⟨U,V,lu,lv,inQ,inJ,joint⟩ :=
    replacement hq inc (directions_sub (fun y => b.f (xorWord (b.h t) y)) hq)
      balance hw.2.1
  have lw : Lin (fun z => xorWord (b.h (U z)) (V z)) := by
    refine ⟨by rw [lu.z,b.lin.z,lv.z,selfAdd],?_⟩
    intro a c
    rw [lu.add,b.lin.add,lv.add,shuffle]
  let c := changeMap b t lw
  let ds := bs.map (restrictMap t lu)
  refine ⟨c::ds,by simp [ds],⟨?_,?_,adjusted_output t lu lv lw inQ inJ slope hw⟩,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact change_copy (hw.1 b (by simp)) t lw
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact change_copy (hw.1 u (by simp [hu])) t (Realize.compose lu u.lin)
  · intro z hz
    apply joint z
    · intro u hu
      exact hz (restrictMap t lu u) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,hu,rfl⟩))
    · exact hz c List.mem_cons_self
  · have h : TagScore.endpoint c ≤ dimS Q := by
      apply dim_subset (reach_sub c []) hq
      rintro _ ⟨z,_,rfl⟩
      exact hq.add (inQ z) (inJ z).1
    unfold projectionSum
    rw [List.map_cons,List.sum_cons]
    exact Nat.add_le_add h (restrict_sum t lu bs)

/-- Eligibility identifies the pure directions. Once the total
    projection dimension is minimal, the head is primitive. -/
theorem primitive_head (hw : Witness f fixed (b::bs))
    (min : UpperIntrinsic.Minimal f fixed (b::bs))
    (el : Eligible K fixed (b::bs)) : Primitive fixed b := by
  intro x Q hx hq inc eq slope
  have pure := (el b bs (.refl _)).2.1
  have balance : dimS (reach b []) + dimS (reach b bs) ≤
      weightOf (fun y => b.f (xorWord x y)) Q := by
    rw [eq,pure]
    exact Nat.le_refl _
  obtain ⟨cs,len,ok,le⟩ := shorten hw hx hq inc balance slope
  have h := Nat.le_trans (min cs len ok) le
  unfold projectionSum at h
  rw [List.map_cons,List.sum_cons] at h
  exact Nat.le_of_add_le_add_right h

theorem primitive_each (hw : Witness f fixed bs)
    (min : UpperIntrinsic.Minimal f fixed bs) (el : Eligible K fixed bs) :
    ∀ b ∈ bs, Primitive fixed b := by
  intro b hb
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hb
  have perm : (xs ++ b::ys).Perm (b::(xs++ys)) := List.perm_middle
  have hw' : Witness f fixed (b::(xs++ys)) :=
    ⟨fun c hc => hw.1 c (perm.mem_iff.mpr hc),faithful_perm perm hw.2.1,
      output_perm perm hw.2.2.1,by rw [← board_perm perm]; exact hw.2.2.2⟩
  apply primitive_head (K:=K) hw'
  · intro cs len hc
    have e : projectionSum (xs ++ b::ys) = projectionSum (b::(xs++ys)) :=
      (perm.map TagScore.endpoint).sum_nat
    rw [← e]
    exact min cs (len.trans perm.length_eq.symm) hc
  · exact fun c rest p => el c rest (perm.trans p)

/-- In particular any maximum witness of the indicated dimension can
    be chosen with primitive projections, including in the fixed-output
    convention. -/
theorem choose_primitive (lim : Limit f K) (hw : Witness f fixed bs)
    (big : bs.length*K ≤ 2*m) :
    ∃ cs : List (Piece m), cs.length = bs.length ∧ Witness f fixed cs ∧
      UpperIntrinsic.Minimal f fixed cs ∧ Eligible K fixed cs ∧ ∀ b ∈ cs, Primitive fixed b := by
  obtain ⟨cs,eq,w,h⟩ := minimize hw
  have el := eligible lim w (by rw [eq];exact big)
  exact ⟨cs,eq,w,h,el,primitive_each w h el⟩

end Slice.Minimal

