import Slice.Coset
import Slice.Minimal

/-!
One part of a split residual of a projection b.  The complementary space
includes the original free directions and any other parts.  The linear
coordinates can mix all bits of the original projection.  The new part c
may use a different common parameter space from b after quotienting.
-/
namespace Slice.PartChart
open Slice.Block Slice.Certificate Slice.SeedGuard

variable {D m n K : Nat} {fixed : Bool} {b : Piece m} {c : Piece n}

/-- The direct sum of a copy of c's domain and W fills the projection.
    Moving the origin and adding a linear bit are allowed. The linear
    bit must be zero for constant output. W contains all free directions
    of b. There is no condition on the score or directions of c. -/
structure Chart (fixed : Bool) (b : Piece m) (c : Piece n) where
  W : Word b.d → Prop
  sub : Block.Sub W
  embed : Word c.d → Word b.d
  lin : Lin embed
  direct : ∀ x, W (embed x) → x = zero c.d
  cover : ∀ z, reach b [] z ↔ ∃ x, W (xorWord z (embed x))
  free : ∀ z, Directions b.f (reach b []) z → W z
  a : Word b.d
  anchor : reach b [] a
  rest : Word b.d → Bool
  change : Word c.d → Bool
  add : ∀ x y, change (xorWord x y) = (change x ^^ change y)
  constant : fixed = true → ∀ x, change x = false
  value : ∀ x v, W v →
    b.f (xorWord (xorWord a (embed x)) v) = (c.f x ^^ change x ^^ rest v)

variable (C : Chart fixed b c)
variable {H I : Word c.d → Prop} {W : Word b.d → Prop}

/-- A direct product inside the original coordinates. -/
def lift (H : Word c.d → Prop) (W : Word b.d → Prop) (z : Word b.d) :=
  ∃ x, H x ∧ W (xorWord z (C.embed x))

theorem lift_sub (hh : Block.Sub H) (hw : Block.Sub W) : Block.Sub (lift C H W) := by
  refine ⟨⟨_,hh.z,by rw [C.lin.z,selfAdd]; exact hw.z⟩,?_⟩
  rintro z u ⟨x,hx,hz⟩ ⟨y,hy,hu⟩
  exact ⟨_,hh.add hx hy,by rw [C.lin.add,shuffle]; exact hw.add hz hu⟩

theorem lift_dim (hh : Block.Sub H) (hw : Block.Sub W) (inc : ∀ z, W z → C.W z) :
    dimS (lift C H W) = dimS H + dimS W := by
  have e : (fun x => H x ∧ W (C.embed x)) = (fun x => zero c.d = x) := by
    funext x
    apply propext
    exact ⟨fun h => (C.direct x (inc _ h.2)).symm,fun h => by
      rw [← h,C.lin.z];exact ⟨hh.z,hw.z⟩⟩
  have h := restricted_grow_count hh hw C.lin
  have z : sizeOfSet (fun x => zero c.d = x) = 1 := singleton _
  change sizeOfSet (lift C H W) * sizeOfSet (fun x => H x ∧ W (C.embed x)) = _ at h
  rw [e,z,Nat.mul_one,(dimS_spec (lift_sub C hh hw)).2,(dimS_spec hw).2,(dimS_spec hh).2,
    ← Nat.pow_add,Nat.add_comm (dimS W)] at h
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 h

theorem full_dim : dimS (reach b []) = c.d + dimS C.W := by
  have h : reach b [] = lift C (all c.d) C.W := by
    funext x
    simp only [C.cover,lift,all,true_and]
  rw [h,lift_dim C (all_sub _) C.sub (fun _ h => h),all_dim]

theorem inside (H : Word c.d → Prop) : ∀ z, lift C H C.W z → reach b [] z := by
  rintro z ⟨x,_,hx⟩
  exact (C.cover z).mpr ⟨x,hx⟩

def origin (x : Word c.d) := xorWord C.a (C.embed x)

theorem origin_mem (x : Word c.d) : reach b [] (origin C x) :=
  (reach_sub _ _).add C.anchor ((C.cover _).mpr ⟨x,by rw [selfAdd];exact C.sub.z⟩)

theorem add_embed (x u : Word c.d) (v : Word b.d) :
    xorWord (xorWord (origin C x) v) (C.embed u) =
    xorWord (origin C (xorWord x u)) v := by
  unfold origin
  rw [C.lin.add,assoc _ v,comm v,← assoc,assoc C.a]

theorem derivative (x u : Word c.d) {v : Word b.d} (hv : C.W v) :
    deriv b.f (C.embed u) (xorWord (origin C x) v) =
    (deriv c.f u x ^^ C.change u) := by
  unfold deriv
  rw [add_embed,origin,origin,C.value _ _ hv,C.value _ _ hv,C.add]
  have bit : ∀ a b c d e : Bool,
      ((a ^^ (b ^^ c) ^^ d) ^^ (e ^^ b ^^ d)) = (a ^^ e ^^ c) := by decide
  exact bit _ _ _ _ _

theorem lifted_derivative (x : Word c.d)
    {w : Word c.d} (hw : Directions (fun z => c.f (xorWord x z)) H w) :
    Directions (fun z => b.f (xorWord (origin C x) z)) (lift C H C.W) (C.embed w) := by
  refine ⟨⟨w,hw.1,by rw [selfAdd]; exact C.sub.z⟩,?_⟩
  rintro z ⟨u,hu,hz⟩
  apply (Coset.translated_diff _ _ _).mp
  have e : xorWord (origin C x) z =
      xorWord (origin C (xorWord x u)) (xorWord z (C.embed u)) := by
    rw [← add_embed,assoc,cancel]
  have g := (Coset.translated_diff _ _ _).mpr (hw.2 u hu)
  have base := derivative C x w C.sub.z
  rw [add0] at base
  rw [e,derivative C _ _ hz,g,base]

theorem free_derivative (x : Word c.d) (hh : Block.Sub H)
    {v : Word b.d} (hv : Directions b.f (reach b []) v) :
    Directions (fun z => b.f (xorWord (origin C x) z)) (lift C H C.W) v := by
  refine ⟨⟨_,hh.z,by rw [C.lin.z,add0]; exact C.free v hv⟩,?_⟩
  intro z hz
  apply (Coset.translated_diff _ _ _).mp
  have eq (t) (ht : reach b [] t) : deriv b.f v t = (b.f v ^^ b.f (zero b.d)) := by
    rw [deriv,hv.2 t ht]
    simp [Bool.xor_comm,Bool.xor_left_comm]
  rw [eq _ ((reach_sub _ _).add (origin_mem C x) (inside C H z hz)),eq _ (origin_mem C x)]

theorem incl (x : Word c.d) (hh : Block.Sub H)
    (inc : ∀ u, I u → Directions (fun z => c.f (xorWord x z)) H u) :
    ∀ z, lift C I (Directions b.f (reach b [])) z →
      Directions (fun z => b.f (xorWord (origin C x) z)) (lift C H C.W) z := by
  rintro z ⟨u,hu,hz⟩
  have sum := (directions_sub _ (lift_sub C hh C.sub)).add
    (free_derivative C x hh hz) (lifted_derivative C x (inc u hu))
  rwa [cancel] at sum

/-- Score comparison with the translated product. At equality the old
    free directions and the newly lifted directions exhaust the new
    constant-difference space. -/
theorem compare_score (lim : Limit b.f (weightOfCopy b))
    (x : Word c.d) (hh : Block.Sub H) (hi : Block.Sub I)
    (inc : ∀ u, I u → Directions (fun z => c.f (xorWord x z)) H u) :
    dimS H + dimS I ≤ c.d ∧
    (dimS H + dimS I = c.d →
      weightOf (fun z => b.f (xorWord (origin C x) z)) (lift C H C.W) = weightOfCopy b ∧
      ∀ z, Directions (fun y => b.f (xorWord (origin C x) y)) (lift C H C.W) z →
        lift C I (Directions b.f (reach b [])) z) := by
  have old := directions_sub b.f (reach_sub b [])
  have large := lift_sub C hi old
  have small := lift_sub C hh C.sub
  have new := directions_sub (fun z => b.f (xorWord (origin C x) z)) small
  have sub := incl C x hh inc
  have rank := dim_subset large new sub
  have bound := lim (origin C x) _ small
  have left := lift_dim C hh C.sub (fun _ h => h)
  have right := lift_dim C hi old C.free
  have total := full_dim C
  unfold weightOfCopy weightOf at bound ⊢
  exact ⟨by omega,fun eq => ⟨by omega,TagScore.same_space large new sub (by omega)⟩⟩

include C in
theorem part_limit (lim : Limit b.f (weightOfCopy b)) : Limit c.f c.d := by
  intro x P hp
  exact (compare_score C lim x hp (directions_sub _ hp) (fun _ hz => hz)).1

theorem zero_on_lift (x : Word c.d) (hh : Block.Sub H)
    (zeroSlope : ∀ u w, H u → I w → deriv c.f w (xorWord x u) = false)
    (fixedSlope : fixed = true → ∀ v, Directions b.f (reach b []) v →
      b.f v = b.f (zero b.d)) (flag : fixed = true) :
    ∀ v, lift C I (Directions b.f (reach b [])) v →
      b.f (xorWord (origin C x) v) = b.f (origin C x) := by
  rintro v ⟨u,hu,hv⟩
  have un := derivative C x u C.sub.z
  have eq := zeroSlope _ _ hh.z hu
  rw [add0] at eq
  rw [add0,eq,C.constant flag,Bool.xor_false,deriv] at un
  have same : b.f (xorWord (origin C x) (C.embed u)) = b.f (origin C x) := by
    simpa using un
  have mem := (reach_sub _ _).add (origin_mem C x)
    ((C.cover (C.embed u)).mpr ⟨u,by rw [selfAdd];exact C.sub.z⟩)
  have result := hv.2 _ mem
  unfold Diff at result
  rw [shuffle,selfAdd,add0,same,fixedSlope flag _ hv] at result
  simpa using result

/-- A translated copy of an ambient optimum is itself bounded by its
    projection score on every translated subspace. -/
theorem copy_limit {f : Word D → Bool} (lim : Limit f K)
    (copy : Copy f b) (eq : weightOfCopy b = K) : Limit b.f (weightOfCopy b) := by
  rw [eq]
  obtain ⟨h,lin,x,rfl⟩ := copy
  intro y P hp
  change weightOf (fun t => f (xorWord x (xorWord y t))) P ≤ K
  simp only [← assoc]
  exact lim _ _ hp

/- A proper shortening of the part would give one of the original
    projection with unchanged score and admissible slopes. -/
include C in
theorem part_noCut (lim : Limit b.f (weightOfCopy b)) (prim : Minimal.Primitive fixed b)
    (slope : fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d)) :
    Coset.NoShortening c.f := by
  intro H I hh hi inc size x keep
  have contained (u : Word c.d) (hu : I u) :
      Directions (fun z => c.f (xorWord x z)) H u := by
    refine ⟨inc _ hu,?_⟩
    intro z hz
    apply (Coset.translated_diff _ _ _).mp
    have zero := keep _ u hh.z hu
    rw [add0] at zero
    exact (keep z u hz hu).trans zero.symm
  obtain ⟨eq,full⟩ := (compare_score C lim x hh hi contained).2 size
  have rank := prim (origin C x) (lift C H C.W) (origin_mem C x) (lift_sub C hh C.sub)
    (inside C H) eq (fun flag v hv => zero_on_lift C x hh keep slope flag v (full _ hv))
  rw [full_dim C,lift_dim C hh C.sub (fun _ h => h)] at rank
  omega

include C in
theorem of_chart (lim : Limit b.f (weightOfCopy b)) (prim : Minimal.Primitive fixed b)
    (slope : fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d))
    (positive : 0 < c.d) (onto : ∀ z, ∃ x, c.h x = z)
    (indec : Coset.Indecomposable c.f) : Coset.Part c :=
  ⟨positive,onto,part_limit C lim,part_noCut C lim prim slope,indec⟩

open Slice.UpperIntrinsic
variable {f : Word D → Bool} {bs : List (Piece m)}

include C in
theorem of_copy (lim : Limit f K) (copy : Copy f b) (eq : weightOfCopy b = K)
    (slope : fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d))
    (prim : Minimal.Primitive fixed b)
    (positive : 0 < c.d) (onto : ∀ z, ∃ x, c.h x = z)
    (indec : Coset.Indecomposable c.f) : Coset.Part c :=
  of_chart C (copy_limit lim copy eq) prim slope positive onto indec

include C in
theorem of_minimal (lim : Limit f K) (hw : Witness f fixed bs)
    (min : UpperIntrinsic.Minimal f fixed bs) (el : Eligible K fixed bs) (hb : b ∈ bs)
    (positive : 0 < c.d) (onto : ∀ z, ∃ x, c.h x = z)
    (indec : Coset.Indecomposable c.f) : Coset.Part c := by
  have prim := Minimal.primitive_each hw min el b hb
  have copy := hw.1 b hb
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hb
  obtain ⟨eq,_,slope⟩ := el b (xs++ys) List.perm_middle
  exact of_copy C lim copy eq slope prim positive onto indec

/-- Before any further splitting, a chart for the residual itself
    exists for every projected table. Its complementary space consists
    exactly of the directions of constant first difference. -/
theorem quotient_chart (fixed : Bool) (b : Piece m) :
    ∃ (r : Nat) (u : Word r → Word b.d), Lin u ∧
      r + dimS (Directions b.f (reach b [])) = dimS (reach b []) ∧
      ∀ (s : Nat) (v : Word s → Word r) (hv : Lin v),
        Nonempty (Chart fixed b ⟨r,1,v,fun x => b.f (u x),hv⟩) := by
  have sub := reach_sub b []
  have free := directions_sub b.f sub
  obtain ⟨r,u,hu,size,ind,inside,cover⟩ := Section.quotient free sub (fun _ h => h.1)
  refine ⟨r,u,hu,size,?_⟩
  intro s v hv
  refine ⟨⟨_,free,u,hu,ind,?_,fun _ h => h,zero b.d,sub.z,
    fun t => b.f t ^^ b.f (zero b.d),fun _ => false,
    fun _ _ => rfl,fun _ _ => rfl,?_⟩⟩
  · intro z
    refine ⟨cover z,?_⟩
    rintro ⟨x,h⟩
    exact (sub_translate sub (inside x) z).mp h.1
  · intro x t ht
    change b.f (xorWord (xorWord (zero b.d) (u x)) t) =
      (b.f (u x) ^^ false ^^ (b.f t ^^ b.f (zero b.d)))
    rw [zeroAdd,ht.2 _ (inside x),Bool.xor_false,Bool.xor_assoc]

/-- A direct summand in a further split also has a chart in the
    original projection. Its new complement absorbs the other summand.
    This permits iteration starting with quotient_chart. -/
theorem subchart (C : Chart fixed b c) {r : Nat} {U : Word r → Word c.d} {V : Word c.d → Prop}
    (lin : Lin U) (sub : Block.Sub V) (ind : ∀ x, V (U x) → x = zero r)
    (span : ∀ z, ∃ x, V (xorWord z (U x)))
    (split : ∀ x z, V z → Diff c.f (U x) z)
    {s : Nat} {v : Word s → Word r} (hv : Lin v) :
    Nonempty (Chart fixed b ⟨r,1,v,fun x => c.f (U x),hv⟩) := by
  refine ⟨⟨_,lift_sub C sub C.sub,fun x => C.embed (U x),Realize.compose lin C.lin,
    ?_,?_,?_,C.a,C.anchor,fun w => c.f (zero c.d) ^^ b.f (xorWord C.a w),
    fun x => C.change (U x),?_,fun flag x => C.constant flag _,?_⟩⟩
  · rintro x ⟨z,hz,e⟩
    rw [← C.lin.add] at e
    have eq := (xor_zero _ _).mp (C.direct _ e)
    exact ind x (eq.symm ▸ hz)
  · intro y
    constructor
    · intro hy
      obtain ⟨z,hz⟩ := (C.cover y).mp hy
      obtain ⟨x,hx⟩ := span z
      exact ⟨x,_,hx,by rw [C.lin.add,shuffle,selfAdd,add0]; exact hz⟩
    · rintro ⟨x,z,_,h⟩
      exact (C.cover y).mpr ⟨xorWord (U x) z,by rw [C.lin.add,← assoc]; exact h⟩
  · intro z hz
    exact ⟨_,sub.z,by rw [C.lin.z,add0];exact C.free _ hz⟩
  · intro x y
    rw [lin.add,C.add]
  · rintro x w ⟨z,hz,hw⟩
    change b.f (xorWord (origin C (U x)) w) =
      (c.f (U x) ^^ C.change (U x) ^^ (c.f (zero c.d) ^^ b.f (xorWord C.a w)))
    have h1 : xorWord (origin C (U x)) w =
        xorWord (origin C (xorWord (U x) z)) (xorWord w (C.embed z)) := by
      rw [← add_embed,assoc,cancel]
    have h2 : xorWord C.a w = xorWord (origin C z) (xorWord w (C.embed z)) := by
      unfold origin
      rw [shuffle,selfAdd,add0]
    rw [h1,h2,origin,origin,C.value _ _ hw,C.value _ _ hw,split _ _ hz,C.add]
    have bit : ∀ a b c d e k : Bool, ((a ^^ b ^^ c) ^^ (d ^^ e) ^^ k) =
        (a ^^ d ^^ (c ^^ (b ^^ e ^^ k))) := by decide
    exact bit _ _ _ _ _ _

end Slice.PartChart
