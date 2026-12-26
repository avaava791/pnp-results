import Slice.Projection
import Slice.Section
import Slice.Realize

/-! Convert results on one injectively parametrized affine restriction
to results about each individual projection of a joint flat. -/
namespace Slice.Layers
open Slice.Block Slice.Certificate Slice.SeedGuard Slice.TagScore
open Slice.MachineColour Slice.Transfer

variable {D m n q p : Nat} {α : Type}

/-- Pull a Boolean summand back to a new parameter space. -/
def pull {u : Word n → Word m} (hu : Lin u) (b : Piece m) : Piece n :=
  ⟨b.d,b.units,fun x => b.h (u x),b.f,Realize.compose hu b.lin⟩

theorem pull_board {u : Word n → Word m} (hu : Lin u) (bs : List (Piece m)) (x : Word n) :
    board (bs.map (pull hu)) x = board bs (u x) := by
  induction bs with
  | nil => rfl
  | cons a bs ih => simp only [List.map_cons,board,ih,pull]

theorem pull_zero {u : Word n → Word m} (hu : Lin u) (bs : List (Piece m)) (x : Word n) :
    vanish (bs.map (pull hu)) x ↔ vanish bs (u x) := by
  simp [vanish,pull]

/-- Coordinates for the image of a single linear map. -/
theorem coordinates {L : Word m → Word D} (lin : Lin L) :
    ∃ (r : Nat) (u : Word r → Word D) (z : Word m → Word r),
      Lin u ∧ (∀ x, u x = zero D → x = zero r) ∧ Lin z ∧
      (∀ x, ∃ y, z y = x) ∧ ∀ y, L y = u (z y) := by
  obtain ⟨r,u,hu,_,inj,span⟩ := Section.basis (project_sub (all_sub m) lin)
  have hi : ∀ x y, u x = u y → x = y := by
    intro x y h
    exact (xor_zero _ _).mp (inj _ (by rw [hu.add,h,selfAdd]))
  have h : ∀ y, ∃ x, L y = u x := fun y => (span _).mp ⟨y,trivial,rfl⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice h
  refine ⟨r,u,z,hu,inj,⟨hi _ _ ?_,fun x y => hi _ _ ?_⟩,?_,hz⟩
  · rw [← hz,lin.z,hu.z]
  · rw [← hz,lin.add,hu.add,← hz,← hz]
  · intro x
    obtain ⟨y,_,e⟩ := (span _).mpr ⟨x,rfl⟩
    exact ⟨y,hi _ _ (by rw [← hz,← e])⟩

theorem image_dim {u : Word n → Word D} (hu : Lin u)
    (hi : ∀ x, u x = zero D → x = zero n)
    {P : Word n → Prop} (hp : Block.Sub P) :
    dimS (project P u) = dimS P := by
  have k : dimS (trim P u) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨v,hv,ne⟩ := dim_positive (trim_sub hp hu) pos
    exact ne (hi v hv.2)
  simpa [k] using (rank_nullity hp hu)

theorem score_chart (g : Word D → Bool) {u : Word n → Word D} (hu : Lin u)
    (hi : ∀ x, u x = zero D → x = zero n) :
    weightOf g (project (all n) u) = TagScore.score (fun x => g (u x)) := by
  have r : Directions g (project (all n) u) =
      project (fixedDiff (fun x => g (u x))) u := by
    funext v
    apply propext
    constructor
    · rintro ⟨⟨x,_,rfl⟩,eq⟩
      refine ⟨x,?_,rfl⟩
      intro y
      have e := eq _ ⟨y,trivial,rfl⟩
      unfold Diff at e
      simp [deriv,hu.add,e,hu.z,Bool.xor_comm,Bool.xor_left_comm]
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,trivial,rfl⟩,?_⟩
      rintro _ ⟨y,_,rfl⟩
      have e := hx y
      simp only [deriv,hu.add,hu.z,zeroAdd] at e
      unfold Diff
      have bit : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → a = (b ^^ c ^^ d) := by decide
      exact bit _ _ _ _ e
  unfold weightOf TagScore.score
  rw [r,image_dim hu hi (all_sub n),all_dim,image_dim hu hi (fixed_sub _)]

def name (label : ∀ d, (Word d → Bool) → Option (V α)) (b : Piece m) :=
  label b.d b.f

/-- The arguments here are individual functions. Neither predicate
quantifies over a joint witness, a matching, or a computation history. -/
structure Tables (α : Type) (q : Nat) where
  ok : ∀ d, (Word d → Bool) → Prop
  label : ∀ d, (Word d → Bool) → Option (V α)
  third : ∀ d f, ok d f → ∀ u v w : Word d, Independent3 u v w →
    ∃ x, deriv (mixed f u v) w x = true
  separate : ∀ {d e r} (f : Word d → Bool) (g : Word e → Bool), ok d f → ok e g →
    d = e → d = r → ∀ (U : Word r → Word d) (W : Word r → Word e),
    Lin U → Lin W → (∀ x, U x = zero d → x = zero r) →
    (∀ x, W x = zero e → x = zero r) →
    (∀ u v x, mixed (fun y => f (U y) ^^ g (W y)) u v x = false) →
    label d f = label e g

def Atom (A : Tables α q) (b : Piece m) :=
  A.ok b.d b.f ∧ b.units = widthTag (name A.label b) ∧ b.d = b.units*q ∧
    ∀ x, ∃ y, b.h y = x

def edgeNames : Option (V α × V α) → List (Option (V α))
  | none => [none]
  | some e => [some e.1,some e.2]

/-- A description of the output on one affine flat at maximum score.
The size condition concerns the dimension of this flat only. -/
def Shape (step : α → α) (a g : α) (A : Tables α q) (p : Nat)
    (F : Word m → Bool) : Prop :=
  ∃ (e : Option (V α × V α)) (xs : List (Piece m)),
    (∀ v ∈ e, Legal step a g v) ∧
    xs.map (name A.label) = edgeNames e ∧ (∀ b ∈ xs, Atom A b) ∧
    F = board xs ∧ 6*q + p ≤ m + e.toList.length*(2*q)

def Restriction {D : Nat} (f : Word D → Bool) (x : Word D) (u : Word m → Word D) :=
  fun t => f (xorWord x (u t))

def Single (step : α → α) (a g : α) (A : Tables α q) (p : Nat)
    (f : Word D → Bool) : Prop :=
  ∀ m (x : Word D) (u : Word m → Word D), Lin u → (∀ t, u t = zero D → t = zero m) →
    TagScore.score (Restriction f x u) ≤ 2*(3*q+p) ∧
    (TagScore.score (Restriction f x u) = 2*(3*q+p) → Shape step a g A p (Restriction f x u))

variable {step : α → α} {a g : α} {A : Tables α q} {f : Word D → Bool}

theorem single_limit (s : Single step a g A p f) : Limit f (2*(3*q+p)) := by
  intro x P hp
  obtain ⟨n,u,hu,_,inj,span⟩ := Section.basis hp
  have e : P = project (all n) u := by
    funext v
    simp only [span,project,all,true_and]
  rw [e,score_chart _ hu inj]
  exact (s n x u hu inj).1

theorem atom_pull {b : Piece m} (hb : Atom A b) {u : Word n → Word m}
    (hu : Lin u) (onto : ∀ x, ∃ y, b.h (u y) = x) :
    Atom A (pull hu b) := ⟨hb.1,hb.2.1,hb.2.2.1,onto⟩

theorem copy_pieces (s : Single step a g A p f) {b : Piece m}
    (cp : Copy f b) (eq : weightOfCopy b = 2*(3*q+p)) :
    ∃ (e : Option (V α × V α)) (xs : List (Piece m)),
    (∀ v ∈ e, Legal step a g v) ∧ xs.map (name A.label) = edgeNames e ∧
    (∀ c ∈ xs, Atom A c) ∧ (∀ t, b.f (b.h t) = board xs t) ∧
    dimS (Directions b.f (reach b [])) ≤ p + e.toList.length*(2*q) := by
  obtain ⟨L,lin,x,rfl⟩ := cp
  obtain ⟨r,u,z,hu,inj,hz,onto,hL⟩ := coordinates lin
  let b : Piece m := ⟨D,1,L,fun y => f (xorWord x y),lin⟩
  have e : reach b [] = project (all r) u := by
    funext y
    apply propext
    constructor
    · rintro ⟨t,_,rfl⟩
      exact ⟨z t,trivial,hL _⟩
    · rintro ⟨w,_,rfl⟩
      obtain ⟨t,rfl⟩ := onto w
      exact ⟨t,fun _ h => (List.not_mem_nil h).elim,(hL _).symm⟩
  change weightOf b.f (reach b []) = _ at eq
  have es := eq
  rw [e,score_chart _ hu inj] at es
  obtain ⟨edge,xs,legal,names,atoms,val,cap⟩ := (s _ x u hu inj).2 es
  refine ⟨edge,xs.map (pull hz),legal,?_,?_,?_,?_⟩
  · rw [List.map_map]; exact names
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    apply atom_pull (atoms _ hc) hz
    intro v
    obtain ⟨w,hw⟩ := (atoms _ hc).2.2.2 v
    obtain ⟨i,rfl⟩ := onto w
    exact ⟨i,hw⟩
  · intro t
    rw [pull_board,← val]
    change f (xorWord x (L t)) = _
    rw [hL]
    rfl
  · have dim : dimS (reach b []) = r := by rw [e,image_dim hu inj (all_sub r),all_dim]
    change dimS (Directions b.f (reach b [])) ≤ _
    unfold weightOf at eq
    omega

theorem atom_third {b : Piece m} (hb : Atom A b) (k : Nat) : ThirdAt k b := by
  right
  intro u v w _ _ _ ind
  obtain ⟨x,hx⟩ := A.third _ _ hb.1 _ _ _ ind
  obtain ⟨y,hy⟩ := hb.2.2.2 x
  exact ⟨y,by rw [hy]; exact hx⟩

theorem rigid (xs : List (Piece m)) (ok : ∀ b ∈ xs, Atom A b) :
    EvenLabels.RigidLabels 0 xs (name A.label) := by
  intro b hb c hc H width sub large ib ic mix
  obtain ⟨r,u,hu,size,inj,span⟩ := Section.basis sub
  have huH (x) : H (u x) := (span _).mpr ⟨x,rfl⟩
  have ib' : ∀ x, b.h (u x) = zero b.d → x = zero r :=
    fun x e => inj _ (ib _ _ (huH x) sub.z (e.trans b.lin.z.symm))
  have ic' : ∀ x, c.h (u x) = zero c.d → x = zero r :=
    fun x e => inj _ (ic _ _ (huH x) sub.z (e.trans c.lin.z.symm))
  have dim := injective_bound (all_sub r) (Realize.compose hu b.lin) (fun x _ => ib' x)
  rw [all_dim] at dim
  refine A.separate b.f c.f (ok _ hb).1 (ok _ hc).1 width (by omega) _ _
    (Realize.compose hu b.lin) (Realize.compose hu c.lin) ib' ic' ?_
  intro x y z
  have h := mix _ _ (huH x) (huH y) (u z)
  simpa only [mixed,deriv,board,hu.add,Bool.xor_false] using h

theorem pull_names {u : Word n → Word m} (hu : Lin u) (xs : List (Piece m))
    (A : Tables α q) :
    (xs.map (pull hu)).map (name A.label) = xs.map (name A.label) := by
  rw [List.map_map]; rfl

/-- Quotient by the common kernel without losing any coordinate image. -/
theorem compress (xs : List (Piece m)) (ok : ∀ b ∈ xs, Atom A b)
    (flat : flatOutput xs) :
    ∃ (r : Nat) (ys : List (Piece r)), r + dimS (vanish xs) = m ∧
      (∀ b ∈ ys, Atom A b) ∧ faithful ys ∧ flatOutput ys ∧
      ys.map (name A.label) = xs.map (name A.label) := by
  obtain ⟨r,u,hu,size,inj,cover⟩ := Section.complement (vanish_sub xs)
  refine ⟨r,xs.map (pull hu),size,?_,?_,?_,pull_names hu xs A⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    apply atom_pull (ok _ hb) hu
    intro v
    obtain ⟨z,rfl⟩ := (ok _ hb).2.2.2 v
    obtain ⟨x,hx⟩ := cover z
    have e := hx b hb
    rw [b.lin.add,xor_zero] at e
    exact ⟨x,e.symm⟩
  · exact fun x hx => inj _ ((pull_zero hu xs x).mp hx)
  · intro x y z
    simpa only [mixed,deriv,pull_board,hu.add] using flat (u x) (u y) (u z)

end Slice.Layers
