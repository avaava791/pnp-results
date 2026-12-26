import Slice.Optimum

namespace Slice.Block
open scoped Classical
variable {d : Nat} {P Q : Word d → Prop} {f g : Word d → Bool}
variable {E : Word d → Word d → Prop}

/-- Directions of constant first difference on the subspace P. -/
def Directions (f : Word d → Bool) (P : Word d → Prop) (v : Word d) : Prop :=
  P v ∧ ∀ x, P x → Diff f x v

theorem directions_sub (f : Word d → Bool) (hp : Sub P) : Sub (Directions f P) := by
  constructor
  · exact ⟨hp.z,fun x _ => by simp [Diff]⟩
  · rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
    refine ⟨hp.add hu hv, fun x hx => ?_⟩
    unfold Diff
    rw [← assoc,ev _ (hp.add hx hu),eu _ hx,ev _ hu]
    cases f x <;> cases f u <;> cases f v <;> cases f (zero d) <;> rfl

def leftImage (E : Word d → Word d → Prop) (u : Word d) := ∃ v, E u v
def rightImage (E : Word d → Word d → Prop) (v : Word d) := ∃ u, E u v

theorem left_sub (he : PairSub E) : Sub (leftImage E) := by
  constructor
  · exact ⟨_,he.z⟩
  · rintro _ _ ⟨_,h⟩ ⟨_,h'⟩; exact ⟨_,he.add h h'⟩

theorem right_sub (he : PairSub E) : Sub (rightImage E) := by
  constructor
  · exact ⟨_,he.z⟩
  · rintro _ _ ⟨_,h⟩ ⟨_,h'⟩; exact ⟨_,he.add h h'⟩

private theorem paired_diff (hc : PairCross f g E E) {x y u v : Word d}
    (h : E x y) (h' : E u v) : Diff f x u ↔ Diff g y v := by
  have e := hc _ _ _ _ h h'
  have bit : ∀ p q r s t z : Bool,
      ((p ^^ q) ^^ (r ^^ s) ^^ (t ^^ z)) = ((p ^^ r ^^ t) ^^ (q ^^ s ^^ z)) := by decide
  rw [bit] at e
  unfold Diff
  constructor
  · intro h₁; rw [h₁] at e; exact Bool.xor_right_inj.mp e
  · intro h₂; rw [h₂] at e; exact Bool.xor_left_inj.mp e

theorem directions_iff (hc : PairCross f g E E) {u v : Word d} (h : E u v) :
    Directions f (leftImage E) u ↔ Directions g (rightImage E) v := by
  constructor
  · rintro ⟨_,hu⟩
    refine ⟨⟨_,h⟩,?_⟩
    rintro y ⟨x,hxy⟩
    exact (paired_diff hc hxy h).mp (hu x ⟨_,hxy⟩)
  · rintro ⟨_,hv⟩
    refine ⟨⟨_,h⟩,?_⟩
    rintro x ⟨y,hxy⟩
    exact (paired_diff hc hxy h).mpr (hv y ⟨_,hxy⟩)

theorem zero_fibers (he : PairSub E) (hc : PairCross f g E E) :
    (∀ u, E u (zero d) → Directions f (leftImage E) u) ∧
    (∀ v, E (zero d) v → Directions g (rightImage E) v) :=
  ⟨fun _ h => (directions_iff hc h).mpr (directions_sub g (right_sub he)).z,
   fun _ h => (directions_iff hc h).mp (directions_sub f (left_sub he)).z⟩

/-- The coset space P / D_f(P) with its induced addition. -/
def directionSetoid (f : Word d → Bool) (hp : Sub P) : Setoid {x // P x} where
  r x y := Directions f P (xorWord x.val y.val)
  iseqv := by
    have hd := directions_sub f hp
    constructor
    · intro x; rw [selfAdd]; exact hd.z
    · intro x y h; rw [comm]; exact h
    · intro x y z h h'
      have h'' := hd.add h h'
      rw [assoc,← assoc y.val,selfAdd,zeroAdd] at h''
      exact h''

abbrev CoreQuot (f : Word d → Bool) (hp : Sub P) := Quotient (directionSetoid f hp)

def classOf (f : Word d → Bool) (hp : Sub P) {x} (hx : P x) : CoreQuot f hp :=
  Quotient.mk (directionSetoid f hp) ⟨x,hx⟩

def classAdd {hp : Sub P} (X Y : CoreQuot f hp) : CoreQuot f hp :=
  Quotient.lift₂ (fun x y => classOf f hp (hp.add x.property y.property)) (by
    intro a b c e h h'
    apply Quotient.sound
    change Directions f P (xorWord (xorWord a.val b.val) (xorWord c.val e.val))
    rw [shuffle]
    exact (directions_sub f hp).add h h') X Y

structure QuotientIso {hp : Sub P} {hq : Sub Q} (T : CoreQuot f hp → CoreQuot g hq) : Prop where
  injective : ∀ X X', T X = T X' → X = X'
  surjective : ∀ Y, ∃ X, T X = Y
  additive : ∀ X X', T (classAdd X X') = classAdd (T X) (T X')

/-- Every allowed pair induces the same correspondence on classes, giving
    a linear isomorphism over the two-element field. -/
theorem quotient_iso (he : PairSub E) (hc : PairCross f g E E) :
    ∃ T : CoreQuot f (left_sub he) → CoreQuot g (right_sub he), QuotientIso T ∧
      ∀ x y (h : E x y), T (classOf f (left_sub he) ⟨y,h⟩) =
        classOf g (right_sub he) ⟨x,h⟩ := by
  have compat {x y u v} (h : E x y) (h' : E u v) :
      classOf f (left_sub he) ⟨y,h⟩ = classOf f (left_sub he) ⟨v,h'⟩ ↔
      classOf g (right_sub he) ⟨x,h⟩ = classOf g (right_sub he) ⟨u,h'⟩ :=
    ⟨fun e => Quotient.sound ((directions_iff hc (he.add h h')).mp (Quotient.exact e)),
     fun e => Quotient.sound ((directions_iff hc (he.add h h')).mpr (Quotient.exact e))⟩
  have chooseY (X : CoreQuot f (left_sub he)) :
      ∃ Y : CoreQuot g (right_sub he), ∀ x y (h : E x y),
        X = classOf f (left_sub he) ⟨y,h⟩ → Y = classOf g (right_sub he) ⟨x,h⟩ := by
    obtain ⟨⟨x,⟨y,h⟩⟩,rfl⟩ := Quotient.exists_rep X
    exact ⟨_,fun _ _ h' => (compat h h').mp⟩
  obtain ⟨T,hT⟩ := Classical.skolem.mp chooseY
  have graph (x y) (h : E x y) := hT _ x y h rfl
  refine ⟨T,⟨?_,?_,?_⟩,graph⟩
  · intro X X' e
    obtain ⟨⟨x,⟨y,h⟩⟩,rfl⟩ := Quotient.exists_rep X
    obtain ⟨⟨u,⟨v,h'⟩⟩,rfl⟩ := Quotient.exists_rep X'
    exact (compat h h').mpr ((graph x y h).symm.trans (e.trans (graph u v h')))
  · intro Y
    obtain ⟨⟨y,⟨x,h⟩⟩,rfl⟩ := Quotient.exists_rep Y
    exact ⟨_,graph x y h⟩
  · intro X X'
    obtain ⟨⟨x,⟨y,h⟩⟩,rfl⟩ := Quotient.exists_rep X
    obtain ⟨⟨u,⟨v,h'⟩⟩,rfl⟩ := Quotient.exists_rep X'
    exact (graph _ _ (he.add h h')).trans
      ((congrArg (fun z => classAdd z (classOf g (right_sub he) ⟨u,h'⟩))
        (graph x y h).symm).trans
        (congrArg (classAdd (T _)) (graph u v h').symm))

/-- Every affine bit on a subspace has a linear part represented by a dot
    product on the ambient cube. -/
theorem extend_slope (hp : Sub P) (ha : ∀ x y, P x → P y → Diff f x y) :
    ∃ a, ∀ x, P x → dot a x = (f x ^^ f (zero d)) := by
  induction d with
  | zero =>
    refine ⟨.nil,?_⟩
    rintro ⟨⟩ _
    simp [dot,zero]
  | succ d ih =>
    let K (x : Word d) := P (.cons false x)
    let F (x : Word d) := f (.cons false x)
    have hk : Sub K := ⟨hp.z,fun hx hy => hp.add hx hy⟩
    have hf : ∀ x y, K x → K y → Diff F x y :=
      fun x y hx hy => ha (.cons false x) (.cons false y) hx hy
    obtain ⟨a,ea⟩ := ih hk hf
    have chooseBit : ∃ b, ∀ x, P (.cons true x) →
        (b ^^ dot a x) = (f (.cons true x) ^^ f (zero (d+1))) := by
      by_cases ex : ∃ u, P (.cons true u)
      · obtain ⟨u,hu⟩ := ex
        refine ⟨f (.cons true u) ^^ f (zero (d+1)) ^^ dot a u,?_⟩
        intro x hx
        have eq : (dot a x ^^ dot a u) = (f (.cons true x) ^^ f (.cons true u)) := by
          have h := ea (xorWord x u) (hp.add hx hu)
          have e : F (xorWord x u) =
              (f (.cons true x) ^^ f (.cons true u) ^^ F (zero d)) := ha _ _ hx hu
          rw [dot_xor,e,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at h
          exact h
        have bit : ∀ p q r s t : Bool, (p ^^ q) = (r ^^ s) → (s ^^ t ^^ q ^^ p) = (r ^^ t) :=
          by decide
        exact bit _ _ _ _ _ eq
      · exact ⟨false,fun x hx => (ex ⟨x,hx⟩).elim⟩
    obtain ⟨b,eb⟩ := chooseBit
    refine ⟨.cons b a,?_⟩
    intro w hx
    cases w with
    | cons c x =>
      cases c
      · simp only [dot,Bool.and_false,Bool.false_xor]; exact ea x hx
      · simpa only [dot,Bool.and_true] using eb x hx

/-- Remove the slope on the directions to obtain a function on the quotient. -/
theorem quotient_bit (f : Word d → Bool) (hp : Sub P) :
    ∃ (H : CoreQuot f hp → Bool) (a : Word d),
      ∀ x (hx : P x), H (classOf f hp hx) = (f x ^^ f (zero d) ^^ dot a x) := by
  obtain ⟨a,ha⟩ := extend_slope (directions_sub f hp)
    (fun x y hx hy => hy.2 x hx.1)
  let F (x : {x // P x}) := f x.val ^^ f (zero d) ^^ dot a x.val
  have well : ∀ x y : {x // P x}, Directions f P (xorWord x.val y.val) → F x = F y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have e := h.2 x hx
    unfold Diff at e
    rw [← assoc,selfAdd,zeroAdd] at e
    have slope := ha _ h
    rw [dot_xor] at slope
    have bit : ∀ p q r s t w : Bool, q = (p ^^ r ^^ s) → (t ^^ w) = (r ^^ s) →
        (p ^^ s ^^ t) = (q ^^ s ^^ w) := by decide
    exact bit _ _ _ _ _ _ e slope
  exact ⟨Quotient.lift F well,a,fun _ _ => rfl⟩

/-- The nonlinear part of either bit is one common quotient function.
    The remaining constants and linear forms are explicit. -/
theorem goursat (he : PairSub E) (hc : PairCross f g E E) :
    ∃ (T : CoreQuot f (left_sub he) → CoreQuot g (right_sub he))
      (H : CoreQuot g (right_sub he) → Bool) (a b : Word d),
      QuotientIso T ∧
      (∀ x y (h : E x y), T (classOf f (left_sub he) ⟨y,h⟩) =
        classOf g (right_sub he) ⟨x,h⟩) ∧
      (∀ x (hx : leftImage E x), H (T (classOf f (left_sub he) hx)) =
        (f x ^^ f (zero d) ^^ dot a x)) ∧
      (∀ y (hy : rightImage E y), H (classOf g (right_sub he) hy) =
        (g y ^^ g (zero d) ^^ dot b y)) := by
  obtain ⟨T,ht,graph⟩ := quotient_iso he hc
  obtain ⟨H,b,hb⟩ := quotient_bit g (right_sub he)
  let R (x : Word d) :=
    if hx : leftImage E x then f x ^^ H (T (classOf f (left_sub he) hx)) else false
  have eval (x y) (h : E x y) :
      R x = ((f x ^^ g y) ^^ (g (zero d) ^^ dot b y)) := by
    have hx : leftImage E x := ⟨y,h⟩
    unfold R
    rw [dite_eq_left hx,graph x y h,hb y ⟨x,h⟩]
    simp only [Bool.xor_assoc]
  have rz : R (zero d) = f (zero d) := by
    rw [eval _ _ he.z,dot_comm,dot_zero]
    simp
  have aff : ∀ x u, leftImage E x → leftImage E u → Diff R x u := by
    rintro x u ⟨y,h⟩ ⟨v,h'⟩
    unfold Diff
    rw [eval _ _ (he.add h h'),eval _ _ h,eval _ _ h',rz,hc _ _ _ _ h h',dot_xor]
    have bit : ∀ p q r s t w : Bool,
        ((p ^^ q ^^ (r ^^ s)) ^^ (s ^^ (t ^^ w))) =
        ((p ^^ (s ^^ t)) ^^ (q ^^ (s ^^ w)) ^^ r) := by decide
    exact bit _ _ _ _ _ _
  obtain ⟨a,ha⟩ := extend_slope (left_sub he) aff
  refine ⟨T,H,a,b,ht,graph,?_,hb⟩
  intro x hx
  rw [ha _ hx,rz]
  unfold R
  rw [dite_eq_left hx]
  have bit : ∀ p q r : Bool, r = (p ^^ q ^^ (p ^^ r ^^ q)) := by decide
  exact bit _ _ _

/-- Pull back the graph of a map of quotient spaces to the original cubes. -/
def quotientGraph {hp : Sub P} {hq : Sub Q} (T : CoreQuot f hp → CoreQuot g hq)
    (x y : Word d) : Prop :=
  ∃ (hx : P x) (hy : Q y), T (classOf f hp hx) = classOf g hq hy

private theorem class_double {hp : Sub P} (X : CoreQuot f hp) :
    classAdd X X = classOf f hp hp.z := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := Quotient.exists_rep X
  apply Quotient.sound
  change Directions f P (xorWord (xorWord x x) (zero d))
  rw [selfAdd,selfAdd]
  exact (directions_sub f hp).z

/-- Conversely the entire pulled-back graph gives an affine restriction.
    Thus using every class representative preserves the joint affine bit. -/
theorem quotient_graph_affine {hp : Sub P} {hq : Sub Q}
    {T : CoreQuot f hp → CoreQuot g hq} (ht : QuotientIso T)
    {H : CoreQuot g hq → Bool} {a b : Word d}
    (hf : ∀ x (hx : P x), H (T (classOf f hp hx)) = (f x ^^ f (zero d) ^^ dot a x))
    (hg : ∀ y (hy : Q y), H (classOf g hq hy) = (g y ^^ g (zero d) ^^ dot b y)) :
    PairSub (quotientGraph T) ∧ PairCross f g (quotientGraph T) (quotientGraph T) := by
  have hs : PairSub (quotientGraph T) := by
    constructor
    · refine ⟨hp.z,hq.z,?_⟩
      have e := ht.additive (classOf f hp hp.z) (classOf f hp hp.z)
      rw [class_double,class_double] at e
      exact e
    · rintro x y u v ⟨hx,hy,e⟩ ⟨hu,hv,e'⟩
      refine ⟨hp.add hx hu,hq.add hy hv,?_⟩
      have et := ht.additive (classOf f hp hx) (classOf f hp hu)
      rw [e,e'] at et
      exact et
  have eval (x y) (h : quotientGraph T x y) :
      (f x ^^ g y) = ((f (zero d) ^^ g (zero d)) ^^ (dot a x ^^ dot b y)) := by
    obtain ⟨hx,hy,eh⟩ := h
    have e := hf x hx
    rw [eh,hg] at e
    have bit : ∀ p q r s t w : Bool, (q ^^ s ^^ w) = (p ^^ r ^^ t) →
        (p ^^ q) = ((r ^^ s) ^^ (t ^^ w)) := by decide
    exact bit _ _ _ _ _ _ e
  refine ⟨hs,?_⟩
  intro x y u v h h'
  rw [eval _ _ (hs.add h h'),eval _ _ h,eval _ _ h',dot_xor,dot_xor]
  have bit : ∀ p q r s t : Bool, (p ^^ ((q ^^ r) ^^ (s ^^ t))) =
      ((p ^^ (q ^^ s)) ^^ (p ^^ (r ^^ t)) ^^ p) := by decide
  exact bit _ _ _ _ _

/-- A linear subspace on which f is affine, of codimension at most b. -/
def AffineWitness (f : Word d → Bool) (b : Nat) : Prop :=
  ∃ B, Sub B ∧ (∀ x y, B x → B y → Diff f x y) ∧ 2^d ≤ 2^b * sizeOfSet B

private theorem size_mono {A B : Word d → Prop} (h : ∀ x, A x → B x) :
    sizeOfSet A ≤ sizeOfSet B := by
  apply total_mono
  intro x
  by_cases ha : A x
  · simp [mark,ha,h _ ha]
  · simp [mark,ha]

private theorem right_factor (he : PairSub E) :
    pairSize E = sizeOfSet (rightImage E) * sizeOfSet (fun x => E x (zero d)) := by
  have ht : PairSub (fun x y => E y x) := ⟨he.z,fun h h' => he.add h h'⟩
  exact (total_swap (fun x y => mark (E x y))).trans (pair_factor ht)

private theorem affine_size {a : Nat} (hf : Charge f (a+1)) (hp : Sub P)
    (ha : ∀ x y, P x → P y → Diff f x y) : 2^a * sizeOfSet P ≤ 2^d := by
  have h := hf P hp ha
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  omega

/-- An affine restriction of g pulls back to one of f, losing at most the
    codimension of the left projection. -/
theorem affine_pullback {a b : Nat} (he : PairSub E) (hc : PairCross f g E E)
    (hf : Charge f (a+1)) (hg : AffineWitness g b) :
    2^a * sizeOfSet (leftImage E) ≤ 2^b * 2^d := by
  obtain ⟨B,hb,ha,hw⟩ := hg
  let F := fun x y => E x y ∧ B y
  have hs : PairSub F := ⟨⟨he.z,hb.z⟩, fun h h' => ⟨he.add h.1 h'.1,hb.add h.2 h'.2⟩⟩
  have hleft : 2^a * sizeOfSet (leftImage F) ≤ 2^d := by
    apply affine_size hf (left_sub hs)
    rintro x u ⟨y,h,hb'⟩ ⟨v,h',hb''⟩
    exact (paired_diff hc h h').mpr (ha _ _ hb' hb'')
  have hright : sizeOfSet (rightImage E) ≤ 2^b * sizeOfSet (rightImage F) := by
    have h := inter_count (right_sub he) hb
    have h' : sizeOfSet (fun y => rightImage E y ∧ B y) ≤ sizeOfSet (rightImage F) := by
      apply size_mono
      rintro y ⟨⟨x,hx⟩,hy⟩
      exact ⟨x,hx,hy⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    calc
      _ ≤ 2^b * sizeOfSet B * sizeOfSet (rightImage E) := Nat.mul_le_mul_right _ hw
      _ = 2^b * (sizeOfSet (rightImage E) * sizeOfSet B) := by ac_rfl
      _ ≤ 2^b * (2^d * sizeOfSet (rightImage F)) :=
        Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.mul_le_mul_left _ h'))
      _ = _ := by ac_rfl
  have hh : pairSize E ≤ 2^b * pairSize F := by
    rw [right_factor he,right_factor hs,← Nat.mul_assoc]
    exact Nat.mul_le_mul hright (size_mono (fun _ hx => ⟨hx,hb.z⟩))
  have hz : Sub (E (zero d)) := ⟨he.z,fun h h' => by simpa only [selfAdd] using he.add h h'⟩
  obtain ⟨j,_,ej⟩ := sub_size hz
  have pos : 0 < sizeOfSet (E (zero d)) := by rw [ej]; exact Nat.two_pow_pos _
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 2^a * pairSize E := by rw [Nat.mul_assoc,pair_factor he]; rfl
    _ ≤ 2^a * (2^b * pairSize F) := Nat.mul_le_mul_left _ hh
    _ = 2^b * (2^a * sizeOfSet (leftImage F) * sizeOfSet (F (zero d))) := by
      rw [pair_factor hs]; unfold leftImage; ac_rfl
    _ ≤ 2^b * (2^d * sizeOfSet (E (zero d))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hleft (size_mono (fun _ h => h.1)))
    _ = _ := by rw [Nat.mul_assoc]

/-- A proper subspace of constant-difference directions can be extended by
    any one new direction in P while keeping the bit affine. -/
private theorem fiber_gain {K : Word d → Prop} {a : Nat}
    (hf : Charge f (a+1)) (hp : Sub P) (hk : Sub K)
    (hi : ∀ v, K v → Directions f P v) {w : Word d} (hw : P w) (hn : ¬K w) :
    2^(a+1) * sizeOfSet K ≤ 2^d := by
  let M := fun u => K u ∨ K (xorWord u w)
  have both {u v} (hu : K (xorWord u w)) (hv : K (xorWord v w)) : K (xorWord u v) := by
    simpa only [shuffle u w v w,selfAdd,add0] using hk.add hu hv
  have hm : Sub M := by
    constructor
    · exact .inl hk.z
    · rintro u v (hu | hu) (hv | hv)
      · exact .inl (hk.add hu hv)
      · exact .inr (by rw [assoc]; exact hk.add hu hv)
      · exact .inr (by rw [comm u v,assoc]; exact hk.add hv hu)
      · exact .inl (both hu hv)
  have incl (x) (h : M x) : P x := by
    rcases h with h | h
    · exact (hi _ h).1
    · exact (sub_translate hp hw _).mp (hi _ h).1
  have aff (x y) (hx : M x) (hy : M y) : Diff f x y := by
    have px := incl x hx
    have py := incl y hy
    rcases hy with hy | hy
    · exact (hi _ hy).2 _ px
    rcases hx with hx | hx
    · unfold Diff
      rw [comm,(hi _ hx).2 _ py,Bool.xor_comm (f y)]
    · have h := (hi _ (both hx hy)).2 x px
      unfold Diff at h ⊢
      rw [← assoc,selfAdd,zeroAdd] at h
      have bit : ∀ p q r s : Bool, q = (p ^^ r ^^ s) → r = (p ^^ q ^^ s) := by decide
      exact bit _ _ _ _ h
  have mass : sizeOfSet M = 2 * sizeOfSet K := by
    have split (x) : @mark (M x) (Classical.propDecidable _) = mark (K x) + mark (K (xorWord x w)) := by
      by_cases hx : K x
      · have h' : ¬K (xorWord x w) := fun h => hn ((sub_translate hk hx _).mp
          (by rw [comm]; exact h))
        simp [mark,M,hx,h']
      · simp [mark,M,hx]
    unfold sizeOfSet
    rw [show (fun x => @mark (M x) (Classical.propDecidable _)) = (fun x => mark (K x) + mark (K (xorWord x w)))
          from funext split,total_add,shift_sum w (fun x => mark (K x)),Nat.two_mul]
  have h := affine_size hf hm aff
  rw [mass,← Nat.mul_assoc,← Nat.pow_succ] at h
  exact h

/-- Quantitative comparison of two different factors. Here a lower-bounds
    the affine cost of f, b is a positive upper bound for that of g, and k
    lower-bounds its core cost. The joint affine restriction costs at most r. -/
theorem asymmetric_cost {a b k r : Nat} (he : PairSub E) (hc : PairCross f g E E)
    (hf : Charge f (a+1)) (hg : AffineWitness g b) (hb : 0 < b)
    (hk : CoreBound g k false) (hr : 2^d * 2^d ≤ 2^r * pairSize E) :
    a + a + k + 1 ≤ r + r + b := by
  let K := fun x => E x (zero d)
  let L := E (zero d)
  have hK : Sub K := ⟨he.z,fun h h' => by simpa only [selfAdd] using he.add h h'⟩
  have hL : Sub L := ⟨he.z,fun h h' => by simpa only [selfAdd] using he.add h h'⟩
  obtain ⟨hl,hr'⟩ := zero_fibers he hc
  have hright := hk (rightImage E) L (right_sub he) hL (fun y hy => ⟨_,hy⟩)
    (fun x y hx hy => (hr' _ hy).2 _ hx) (by simp)
  have hleft : 2^(a+a+1) * (sizeOfSet (leftImage E) * sizeOfSet K) ≤
      2^b * (2^d * 2^d) := by
    by_cases ex : ∃ x, leftImage E x ∧ ¬ K x
    · obtain ⟨x,hx,hn⟩ := ex
      have hg' := fiber_gain hf (left_sub he) hK hl hx hn
      have ht := affine_pullback he hc hf hg
      rw [Nat.add_assoc,Nat.pow_add]
      calc
        _ = (2^a * sizeOfSet (leftImage E)) * (2^(a+1) * sizeOfSet K) := by ac_rfl
        _ ≤ (2^b * 2^d) * 2^d := Nat.mul_le_mul ht hg'
        _ = _ := by rw [Nat.mul_assoc]
    · have e : leftImage E = K := by
        funext x
        exact propext ⟨fun hx => Classical.byContradiction (fun hn => ex ⟨x,hx,hn⟩),
                       fun hx => ⟨_,hx⟩⟩
      have h := affine_size hf hK (fun x y hx hy => (hl _ hy).2 x ⟨_,hx⟩)
      rw [e,Nat.pow_add,Nat.pow_add]
      calc
        _ = 2^1 * ((2^a * sizeOfSet K) * (2^a * sizeOfSet K)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb) (Nat.mul_le_mul h h)
  let N := 2^d * 2^d
  have hpair : 2^(a+a+k+1) * (pairSize E * pairSize E) ≤ 2^b * N * N := by
    rw [show a+a+k+1 = a+a+1+k by omega,Nat.pow_add]
    calc
      _ = (2^(a+a+1) * (sizeOfSet (leftImage E) * sizeOfSet K)) *
          (2^k * (sizeOfSet (rightImage E) * sizeOfSet L)) := by
            conv => lhs; rhs; lhs; rw [pair_factor he]
            conv => lhs; rhs; rhs; rw [right_factor he]
            unfold leftImage K L
            ac_rfl
      _ ≤ _ := Nat.mul_le_mul hleft hright
  have hp : 0 < N := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have bound : 2^(a+a+k+1) ≤ 2^(r+r+b) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
    calc
      _ ≤ 2^(a+a+k+1) * ((2^r * pairSize E) * (2^r * pairSize E)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hr)
      _ = (2^r * 2^r) * (2^(a+a+k+1) * (pairSize E * pairSize E)) := by ac_rfl
      _ ≤ (2^r * 2^r) * (2^b * N * N) := Nat.mul_le_mul_left _ hpair
      _ = _ := by rw [Nat.pow_add,Nat.pow_add]; ac_rfl
  exact Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge bound
    (Nat.pow_lt_pow_right (by decide) h))

end Slice.Block
