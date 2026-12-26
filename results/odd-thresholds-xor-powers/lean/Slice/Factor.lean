import Slice.Representatives

/-! Every residual admits a decomposition into indecomposable functions
of independent groups of linear coordinates. The same decomposition
works in every occurrence of that residual, with arbitrary surrounding
free directions. No uniqueness of decomposition is required. -/
namespace Slice.Factor
open Slice.Block Slice.ResidualParity Slice.SeedGuard

variable {d r n m : Nat} {fixed : Bool} {L R : Word d → Prop}

/-- A system of coordinates for one side of a direct sum. -/
structure Coord (L R : Word d → Prop) (r : Nat) where
  embed : Word r → Word d
  lin : Lin embed
  inside : ∀ x, L (embed x)
  direct : ∀ x, R (embed x) → x = zero r
  read : Word d → Word r
  linear : Lin read
  residue : ∀ x, R (xorWord x (embed (read x)))
  retract : ∀ y, read (embed y) = y

theorem coordinates (hl : Block.Sub L) (hr : Block.Sub R)
    (full : ∀ z, ∃ u v, L u ∧ R v ∧ z = xorWord u v)
    (ind : ∀ x, L x → R x → x = zero d) : Nonempty (Coord L R (dimS L)) := by
  obtain ⟨r,u,hu,e,inj,span⟩ := Section.basis hl
  subst r
  have mem (x) : L (u x) := (span _).mpr ⟨x,rfl⟩
  have direct (x) (h : R (u x)) : x = zero _ := inj _ (ind _ (mem x) h)
  have cover (z) : ∃ x, R (xorWord z (u x)) := by
    obtain ⟨a,b,ha,hb,rfl⟩ := full z
    obtain ⟨x,rfl⟩ := (span _).mp ha
    exact ⟨x,by rw [comm (u x) b,cancel]; exact hb⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice cover
  have unique (z x) (h : R (xorWord z (u x))) : v z = x := by
    apply (xor_zero _ _).mp
    apply direct
    have t := hr.add (hv z) h
    rwa [shuffle,selfAdd,zeroAdd,← hu.add] at t
  refine ⟨⟨u,hu,mem,direct,v,⟨unique _ _ ?_,?_⟩,hv,?_⟩⟩
  · rw [hu.z,selfAdd]
    exact hr.z
  · intro x y
    apply unique
    rw [hu.add,shuffle]
    exact hr.add (hv x) (hv y)
  · intro y
    apply unique
    rw [selfAdd]
    exact hr.z

theorem sum_dimensions (hl : Block.Sub L) (hr : Block.Sub R)
    (full : ∀ z, ∃ u v, L u ∧ R v ∧ z = xorWord u v)
    (ind : ∀ x, L x → R x → x = zero d) : dimS L + dimS R = d := by
  have sum : Coset.spanSum L R = all d := by
    funext x
    apply propext
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := full x
    exact ⟨u,hu,by rw [comm u v,cancel]; exact hv⟩
  have inter : (fun x => L x ∧ R x) = (fun x => zero d = x) := by
    funext x
    exact propext ⟨fun h => (ind x h.1 h.2).symm, by rintro rfl; exact ⟨hl.z,hr.z⟩⟩
  have z : dimS (fun x => zero d = x) = 0 := by
    have h : sizeOfSet (fun x => zero d = x) = 1 := Slice.singleton _
    rw [dimS,h]
    rfl
  rw [← Coset.sum_rank hl hr,sum,inter,z,all_dim,Nat.add_zero]

theorem reconstruct (hl : Block.Sub L) (hr : Block.Sub R)
    (ind : ∀ x, L x → R x → x = zero d) (U : Coord L R r) (V : Coord R L n)
    (x : Word d) : x = xorWord (U.embed (U.read x)) (V.embed (V.read x)) := by
  have e := ind _ (hl.add (V.residue x) (U.inside (U.read x)))
    (by rw [assoc,comm (V.embed _),← assoc]; exact hr.add (U.residue x) (V.inside _))
  rw [assoc,comm (V.embed _)] at e
  exact (xor_zero _ _).mp e

theorem const_equiv (F G : Word d → Bool) (t : Bool) (eq : ∀ x, F x = (G x ^^ t)) :
    Equivalent fixed G F := by
  constructor
  · intro a b x
    simp only [mixed,deriv,eq]
    have bit : ∀ a b c f t : Bool, ((a ^^ b) ^^ (c ^^ f)) =
        (((a ^^ t) ^^ (b ^^ t)) ^^ ((c ^^ t) ^^ (f ^^ t))) := by decide
    exact bit _ _ _ _ _
  · intro flag x
    simp [eq]

theorem lift_chart {u : Word d → Word r} (hu : Lin u) {b : Piece m} {c : Piece r}
    (h : Nonempty (PartChart.Chart fixed b c)) :
    Nonempty (PartChart.Chart fixed b (Layers.pull hu c)) := by
  obtain ⟨C⟩ := h
  exact ⟨⟨C.W,C.sub,C.embed,C.lin,C.direct,C.cover,C.free,C.a,C.anchor,C.rest,C.change,
    C.add,C.constant,C.value⟩⟩

theorem width_pull {u : Word d → Word r} (hu : Lin u) (ys : List (Piece r)) :
    Coset.width (ys.map (Layers.pull hu)) = Coset.width ys := by
  simp [Coset.width,List.map_map,Function.comp_def,Layers.pull]

theorem board_pull {u : Word d → Word r} {v : Word d → Word n}
    (hu : Lin u) (hv : Lin v) (ys : List (Piece r)) (zs : List (Piece n)) :
    board (ys.map (Layers.pull hu) ++ zs.map (Layers.pull hv)) =
      fun x => board ys (u x) ^^ board zs (v x) := by
  funext x
  have ap (A B : List (Piece d)) : board (A++B) x = (board A x ^^ board B x) := by
    induction A with
    | nil => simp [board]
    | cons a as ih => simp [board,ih]
  rw [ap,Layers.pull_board,Layers.pull_board]

def Basic (b : Piece d) :=
  0 < b.d ∧ (∀ z, ∃ x, b.h x = z) ∧ Coset.Indecomposable b.f

theorem basic_pull (U : Coord L R r) (ys : List (Piece r)) (good : ∀ y ∈ ys, Basic y) :
    ∀ y ∈ ys.map (Layers.pull U.linear), Basic y := by
  intro y hy
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  obtain ⟨pos,onto,inde⟩ := good b hb
  refine ⟨pos,?_,inde⟩
  intro z
  obtain ⟨x,rfl⟩ := onto z
  exact ⟨U.embed x,congrArg b.h (U.retract x)⟩

def Whole (F : Word d → Bool) : Piece d := ⟨d,1,fun x => x,F,⟨rfl,fun _ _ => rfl⟩⟩

theorem external (U : Coord L R r) {F : Word d → Bool}
    (hr : Block.Sub R) (diff : ∀ x y, L x → R y → Diff F x y)
    {b : Piece m} (C : PartChart.Chart fixed b (Whole F)) :
    Nonempty (PartChart.Chart fixed b (Whole (fun x => F (U.embed x)))) := by
  exact PartChart.subchart C U.lin hr U.direct (fun x => ⟨U.read x,U.residue x⟩)
    (fun x z hz => diff _ _ (U.inside x) hz)
    (show Lin (fun x : Word r => x) from ⟨rfl,fun _ _ => rfl⟩)

/-- A splitting exists, including in width zero. The last clause allows a
single choice of splitting to be used inside every chart of this function. -/
theorem split {d : Nat} (fixed : Bool) (F : Word d → Bool) :
    ∃ ys : List (Piece d), faithful ys ∧ Coset.width ys = d ∧ Equivalent fixed F (board ys) ∧
      (∀ y ∈ ys, 0 < y.d ∧ (∀ z, ∃ x, y.h x = z) ∧ Coset.Indecomposable y.f) ∧
      (∀ {m : Nat} (b : Piece m), Nonempty (PartChart.Chart fixed b
        (⟨d,1,fun x => x,F,⟨rfl,fun _ _ => rfl⟩⟩ : Piece d)) →
        ∀ y ∈ ys, Nonempty (PartChart.Chart fixed b y)) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases z : d = 0
    · subst d
      refine ⟨[],fun x _ => by cases x; rfl,rfl,?_,by simp,by simp⟩
      exact const_equiv (board []) F (F (zero 0)) (fun x => by cases x; simp [board,zero])
    by_cases stop : Coset.Indecomposable F
    · refine ⟨[Whole F],fun x h => h _ (List.mem_cons_self),?_,?_,?_,?_⟩
      · simp [Coset.width,Whole]
      · have e : board [Whole F] = F := by funext x; simp [board,Whole]
        rw [e]
        exact ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩
      · intro y hy
        obtain rfl := List.mem_singleton.mp hy
        exact ⟨Nat.pos_of_ne_zero z,fun x => ⟨x,rfl⟩,stop⟩
      · intro m b C y hy
        obtain rfl := List.mem_singleton.mp hy
        exact C
    unfold Coset.Indecomposable at stop
    simp only [Classical.not_forall,not_or] at stop
    obtain ⟨L,R,hl,hr,full,ind,diff,lpos,rpos⟩ := stop
    have sum := sum_dimensions hl hr full ind
    have swap (x) : ∃ u v, R u ∧ L v ∧ x = xorWord u v := by
      obtain ⟨u,v,a,b,rfl⟩ := full x
      exact ⟨v,u,b,a,comm u v⟩
    have reverse (x y) (hx : R x) (hy : L y) : Diff F x y := by
      rw [Diff,comm x y,diff _ _ hy hx,Bool.xor_comm (F y) (F x)]
    obtain ⟨U⟩ := coordinates hl hr full ind
    obtain ⟨V⟩ := coordinates hr hl swap (fun x a b => ind x b a)
    obtain ⟨ys,fy,wy,ey,gy,cy⟩ := ih (dimS L) (by omega) (fun x => F (U.embed x))
    obtain ⟨zs,fz,wz,ez,gz,cz⟩ := ih (dimS R) (by omega) (fun x => F (V.embed x))
    refine ⟨ys.map (Layers.pull U.linear) ++ zs.map (Layers.pull V.linear),?_,?_,?_,?_,?_⟩
    · intro x hx
      have x₁ := fy _ ((Layers.pull_zero U.linear ys x).mp
        (fun _ h => hx _ (List.mem_append_left _ h)))
      have x₂ := fz _ ((Layers.pull_zero V.linear zs x).mp
        (fun _ h => hx _ (List.mem_append_right _ h)))
      exact (reconstruct hl hr ind U V x).trans (by rw [x₁,x₂,U.lin.z,V.lin.z,add0])
    · rw [show ∀ (xs ts : List (Piece d)), Coset.width (xs++ts) =
          Coset.width xs + Coset.width ts from fun xs ts => by simp [Coset.width],
        width_pull,width_pull,wy,wz,sum]
    · rw [board_pull]
      refine Representatives.merge (const_equiv F _ (F (zero d)) ?_)
        (combine (pull ey U.linear) (pull ez V.linear))
      intro x
      exact (congrArg F (reconstruct hl hr ind U V x)).trans
        (diff _ _ (U.inside _) (V.inside _))
    · intro y hy
      exact (List.mem_append.mp hy).elim (basic_pull U ys gy y) (basic_pull V zs gz y)
    · rintro m b ⟨C⟩ y hy
      rcases List.mem_append.mp hy with h|h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact lift_chart U.linear (cy b (external U hr diff C) _ ht)
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact lift_chart V.linear (cz b (external V hl reverse C) _ ht)

end Slice.Factor

