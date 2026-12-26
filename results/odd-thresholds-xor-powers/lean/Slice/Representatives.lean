import Slice.Bounds

/-! For the upper bound, an affine section shared by two charts induces
an explicit affine equivalence of their residuals, even for unrelated
choices of origins and arbitrary output corrections. The set of different
residual types can then be enumerated without an input list. -/
namespace Slice.Representatives
open Slice.Block Slice.Certificate Slice.ResidualParity Slice.UpperIntrinsic
open Slice.SeedGuard

variable {D r s m k : Nat} {fixed : Bool}
  {β : Type} {w : β → Nat} {A : ∀ b, Word (w b) → Bool} {ts us : List β}
  {f : Word D → Bool}

def Aff (u : Word r → Word s) :=
  ∀ x y z, u (xorWord (xorWord x y) z) = xorWord (xorWord (u x) (u y)) (u z)

def Same (fixed : Bool) (F : Word r → Bool) (G : Word s → Bool) : Prop :=
  ∃ M : Word r → Word s, Aff M ∧ (∀ u v, M u = M v → u = v) ∧
    (∀ v, ∃ u, M u = v) ∧ Equivalent fixed F (fun x => G (M x))

theorem offset {u : Word r → Word s} (l : Lin u) (a : Word s) :
    Aff (fun x => xorWord a (u x)) := by
  intro x y z
  dsimp only
  rw [l.add,l.add,shuffle a _ a,selfAdd,zeroAdd,← assoc (xorWord (u x) (u y)) a,
    comm _ a,assoc a (xorWord (u x) (u y))]

theorem on_affine {F G : Word s → Bool} (e : Equivalent fixed F G)
    {u : Word r → Word s} (h : Aff u) :
    Equivalent fixed (fun x => F (u x)) (fun x => G (u x)) := by
  have add (x y) :
      u (xorWord x y) = xorWord (u x) (xorWord (u (zero r)) (u y)) := by
    simpa only [add0,assoc] using h x (zero r) y
  constructor
  · intro a b x
    simpa only [mixed,deriv,add] using
      e.second (xorWord (u (zero r)) (u a)) (xorWord (u (zero r)) (u b)) (u x)
  · intro flag x
    exact (e.constant flag _).trans (e.constant flag _).symm

theorem merge {F G H : Word s → Bool} (e : Equivalent fixed F G)
    (d : Equivalent fixed F H) : Equivalent fixed G H := by
  refine ⟨fun x y z => (e.second x y z).symm.trans (d.second x y z),?_⟩
  intro hf x
  have a := e.constant hf x
  have b := d.constant hf x
  have bit : ∀ u v w a b c : Bool, (u ^^ v) = (a ^^ b) → (u ^^ w) = (a ^^ c) →
    (v ^^ w) = (b ^^ c) := by decide
  exact bit _ _ _ _ _ _ a b

theorem common {F : Word r → Bool} {G : Word s → Bool} {u : Word r → Word D}
    {v : Word s → Word D} (hu : Aff u) (hv : Aff v)
    (iu : ∀ x y, u x = u y → x = y) (iv : ∀ x y, v x = v y → x = y)
    (cover : ∀ z, (∃ x, z = u x) ↔ ∃ x, z = v x)
    (a : Equivalent fixed (fun x => f (u x)) F)
    (b : Equivalent fixed (fun x => f (v x)) G) : Same fixed F G := by
  obtain ⟨M,e⟩ := Classical.axiomOfChoice (fun x => (cover (u x)).mp ⟨x,rfl⟩)
  have hm : Aff M := by
    intro x y z
    apply iv
    rw [← e,hv,← e,← e,← e,hu]
  refine ⟨M,hm,fun x y h => iu _ _ (by rw [e x,e y,h]),?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := (cover (v y)).mpr ⟨y,rfl⟩
    exact ⟨x,iv _ _ ((e x).symm.trans hx.symm)⟩
  · apply merge a
    have he : (fun x => f (u x)) = fun x => f (v (M x)) := by funext x; rw [e]
    rw [he]
    exact on_affine b hm

def loc (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1)))
    (x : Word (width w ts)) := join (affine C.r (width w ts) t x) x

def point (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1)))
    (x : Word (width w ts)) := xorWord C.anchor (C.embed (loc C t x))

theorem aff_loc (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1))) :
    Aff (loc C t) := by
  have join_add {a b : Nat} (x y : Word a) (u v : Word b) :
      join (xorWord x y) (xorWord u v) = xorWord (join x u) (join y v) := by
    induction x with
    | nil => cases y; rfl
    | cons _ _ ih => cases y; simp [join,xorWord,ih]
  intro x y z
  unfold loc
  rw [← join_add,← join_add]
  exact congrArg (fun u => join u (xorWord (xorWord x y) z))
    (offset (matrix_lin C.r (width w ts) (back C.r t)) (front _ C.r t) x y z)

theorem aff_point (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1))) :
    Aff (point C t) := by
  intro x y z
  unfold point
  rw [aff_loc]
  exact offset C.lin C.anchor _ _ _

theorem inj_point (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1))) :
    ∀ x y, point C t x = point C t y → x = y := by
  intro x y h
  have eq := Raw.cancel_left _ _ _ h
  have j : loc C t x = loc C t y :=
    (xor_zero _ _).mp (C.inj _ (by rw [C.lin.add,eq,selfAdd]))
  simpa only [loc,back_join] using congrArg (back C.r) j

theorem value (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1))) :
    Equivalent fixed (fun x => f (point C t x)) (observe A ts) := by
  simpa only [point,loc,back_join] using on_affine C.value (aff_loc C t)

theorem shared (C : Chart f k fixed A ts) (E : Chart f k fixed A us)
    {t : Word (C.r*(width w ts+1))} {z : Word (E.r*(width w us+1))}
    (eq : graph C t = graph E z) : Same fixed (observe A ts) (observe A us) :=
  common (aff_point C t) (aff_point E z) (inj_point C t) (inj_point E z)
    (fun y => Iff.of_eq (congrFun eq y)) (value C t) (value E z)

theorem list_of_injection {X Y : Type} (u : X → Y)
    (inj : ∀ a b, u a = u b → a = b) (ys : List Y) :
    ∃ xs : List X, xs.Nodup ∧ ∀ a, u a ∈ ys → a ∈ xs := by
  induction ys with
  | nil => exact ⟨[],by simp⟩
  | cons y ys ih =>
    obtain ⟨xs,nd,hx⟩ := ih
    by_cases fresh : ∃ a, u a = y ∧ a ∉ xs
    · obtain ⟨a,rfl,ha⟩ := fresh
      refine ⟨a::xs,List.nodup_cons.mpr ⟨ha,nd⟩,?_⟩
      intro b hb
      exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp (inj b a) (hx b))
    · refine ⟨xs,nd,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with e|h
      · exact Classical.byContradiction (fun hn => fresh ⟨b,e,hn⟩)
      · exact hx b h

theorem all_flats (D : Nat) :
    ∃ ys : List (Word D → Prop), ∀ s, s ≤ D → ∀ P, Flat s P → P ∈ ys := by
  have at_s (s : Nat) : ∃ ys : List (Word D → Prop), s ≤ D → ∀ P, Flat s P → P ∈ ys := by
    by_cases h : s ≤ D
    · obtain ⟨ys,_,a⟩ := FlatCodes.cover D s h
      exact ⟨ys,fun _ => a⟩
    exact ⟨[],fun e => (h e).elim⟩
  obtain ⟨ys,hy⟩ := Classical.axiomOfChoice at_s
  exact ⟨(List.range (D+1)).flatMap ys,fun s hs P hp =>
    List.mem_flatMap.mpr ⟨s,List.mem_range.mpr (by omega),hy s hs P hp⟩⟩

/-- No finiteness, enumeration, or disjointness hypothesis. Different
representatives are required to have different affine residual types. -/
structure Unary (f : Word D → Bool) (fixed : Bool) (k : Nat) where
  R : Type
  B : Type
  w : B → Nat
  tables : ∀ z, Word (w z) → Bool
  parts : R → List B
  chart : ∀ t, Chart f k fixed tables (parts t)
  separated : ∀ a b, Same fixed (observe tables (parts a)) (observe tables (parts b)) → a = b
  tag : ∀ d, (Word d → Bool) → B
  invariant : Catalogue.Invariant fixed tag
  split : ∀ {m} (b : Piece m), Copy f b → weightOfCopy b = 2*k →
    (fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d)) →
    Slice.Minimal.Primitive fixed b →
    ∃ t, ∃ ys : List (Piece m), ys.map (Catalogue.label tag) = parts t ∧
      (∀ y ∈ ys, 0 < y.d ∧ (∀ z, ∃ x, y.h x = z) ∧ Coset.Indecomposable y.f ∧
        Nonempty (PartChart.Chart fixed b y)) ∧
      Equivalent fixed (fun x => b.f (b.h x)) (board ys) ∧
      Coset.width ys + 2*dimS (Directions b.f (reach b [])) = 2*k

variable (U : Unary f fixed k)

theorem enumerate : ∃ pool : List U.R, pool.Nodup ∧ ∀ t, t ∈ pool := by
  let J : U.R → Word D → Prop := fun t => graph (U.chart t) (zero _)
  have inj : ∀ a b, J a = J b → a = b :=
    fun a b h => U.separated a b (shared _ _ h)
  obtain ⟨ys,hy⟩ := all_flats D
  obtain ⟨xs,nd,cover⟩ := list_of_injection J inj ys
  refine ⟨xs,nd,fun t => cover t (hy _ ?_ _ (graph_flat (U.chart t) (zero _)))⟩
  have e := SeedGuard.injective_bound (all_sub _) (U.chart t).lin
    (fun x _ => (U.chart t).inj x)
  rw [all_dim] at e
  omega

include U in
theorem catalogue : Nonempty (Bounds.Local f fixed k) := by
  obtain ⟨xs,nd,complete⟩ := enumerate U
  refine ⟨⟨U.R,U.B,U.w,U.tables,xs,nd,U.parts,U.chart,?_,U.tag,U.invariant,?_⟩⟩
  · exact fun a _ b _ _ _ e => U.separated a b (shared _ _ e)
  · intro m b h eq slope prim
    obtain ⟨t,h⟩ := U.split b h eq slope prim
    exact ⟨t,complete t,h⟩

theorem extremal {m₀ : Nat}
    (lower : CounterFamily.Geometry m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ D) (hd₀ : 12*m₀ ≤ D)
    (unary : ∀ (f : Word D → Bool) k, Sharp.MaxAt f false 2 (2*k) →
      Nonempty (Unary f fixed k)) :
    ∃ limit, CounterFamily.Maximum D fixed limit ∧
      2^((Interpolate.choose D)^2+1)-1 ≤ limit ∧
      D^2 / 36 ≤ limit.log2 + D * (21 + 7*(D+2).log2) ∧
      D^2 ≤ 144 * limit.log2 ∧ limit < 8*2^((D+1)^2 / 8) := by
  apply Bounds.extremal lower hm₀ hd hd₀
  intro g t ref
  obtain ⟨cat⟩ := unary g t ref
  exact catalogue cat

end Slice.Representatives
