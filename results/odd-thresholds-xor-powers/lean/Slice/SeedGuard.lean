import Slice.TagScore
import Slice.Quotient

/-!
Score exclusion for a selector W, a d-bit input X and two r-bit guard
halves U,V. A single invalid W-fiber already supplies the bilinear test.
The constant-difference directions on the entire parametrization must
pair trivially with every pure direction in this fiber.
-/
namespace Slice.SeedGuard
open Slice.Block Slice.TagScore
open scoped Classical

variable {m n r w d p : Nat}

def project (P : Word m → Prop) (L : Word m → Word n) (v : Word n) :=
  ∃ x, P x ∧ v = L x

def trim (P : Word m → Prop) (L : Word m → Word n) (x : Word m) :=
  P x ∧ L x = zero n

def all (m : Nat) : Word m → Prop := fun _ => True

theorem all_sub (m : Nat) : Sub (all m) := ⟨trivial,fun _ _ => trivial⟩

theorem all_dim (m : Nat) : dimS (all m) = m := by
  simp [all,dimS,sizeOfSet,mark,total_const,Nat.log2_two_pow]

theorem trim_sub {P : Word m → Prop} {L : Word m → Word n} (hP : Sub P) (hL : Lin L) :
    Sub (trim P L) := by
  refine ⟨⟨hP.z,hL.z⟩,?_⟩
  intro u v hu hv
  exact ⟨hP.add hu.1 hv.1,by rw [hL.add,hu.2,hv.2,selfAdd]⟩

theorem project_sub {P : Word m → Prop} {L : Word m → Word n} (hP : Sub P) (hL : Lin L) :
    Sub (project P L) := by
  refine ⟨⟨_,hP.z,hL.z.symm⟩,?_⟩
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨_,hP.add hx hy,(hL.add _ _).symm⟩

theorem rank_nullity {P : Word m → Prop} {L : Word m → Word n}
    (hP : Sub P) (hL : Lin L) :
    dimS (trim P L) + dimS (project P L) = dimS P := by
  let Z := fun y => zero n = y
  have hz : Sub Z := ⟨rfl,by rintro _ _ rfl rfl; exact (selfAdd _).symm⟩
  have hc := restricted_grow_count hP hz hL
  have hZ : sizeOfSet Z = 1 := singleton _
  have flip (w : Word n) : Z w ↔ w = zero n := eq_comm
  have h1 : (fun y => ∃ x, P x ∧ Z (xorWord y (L x))) = project P L := by
    funext y; simp only [flip,xor_zero,project]
  have h2 : (fun x => P x ∧ Z (L x)) = trim P L := by
    funext x; simp only [flip,trim]
  rw [h1,h2,hZ,Nat.one_mul,(dimS_spec (project_sub hP hL)).2,
    (dimS_spec (trim_sub hP hL)).2,(dimS_spec hP).2,Nat.mul_comm,← Nat.pow_add] at hc
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 hc

theorem rank_bound {P : Word m → Prop} {L : Word m → Word n}
    (hP : Sub P) (hL : Lin L) :
    dimS P ≤ dimS (trim P L) + n := by
  rw [← rank_nullity hP hL]
  exact Nat.add_le_add_left (dimS_spec (project_sub hP hL)).1 _

theorem injective_bound {P : Word m → Prop} {L : Word m → Word n}
    (hP : Sub P) (hL : Lin L) (hi : ∀ x, P x → L x = zero n → x = zero m) :
    dimS P ≤ n := by
  have h0 : dimS (trim P L) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨x,hx,hne⟩ := dim_positive (trim_sub hP hL) hpos
    exact hne (hi x hx.1 hx.2)
  have := rank_bound hP hL
  omega

theorem projected_bound {P : Word m → Prop} {L : Word m → Word n}
    (hP : Sub P) (hL : Lin L) :
    dimS P ≤ dimS (trim P L) + dimS (project (all m) L) := by
  have hi := dim_subset (project_sub hP hL) (project_sub (all_sub m) hL) (by
    rintro _ ⟨x,_,rfl⟩; exact ⟨x,trivial,rfl⟩)
  have := rank_nullity hP hL
  omega

noncomputable def row (P : Word r → Prop) (v : Word r) :=
  total fun z => mark (P z) * (2 * ok (dot v z))

theorem row_flat {P : Word r → Prop} (v : Word r)
    (h : ∀ z, P z → dot v z = false) :
    row P v = sizeOfSet P + sizeOfSet P := by
  unfold row sizeOfSet
  rw [← total_add]
  apply congrArg total
  funext z
  by_cases hz : P z
  · simp [mark,hz,h z hz,ok]
  simp [mark,hz]

theorem row_balanced {P : Word r → Prop} (hp : Sub P) (v z : Word r)
    (hz : P z) (one : dot v z = true) :
    row P v = sizeOfSet P := by
  let f := fun x => mark (P x) * (2 * ok (dot v x))
  have he : total (fun x => f x + f (xorWord x z)) = sizeOfSet P + sizeOfSet P := by
    unfold sizeOfSet
    rw [← total_add]
    apply congrArg total
    funext x
    simp only [f,dot_xor,one,sub_translate hp hz]
    cases dot v x <;> simp [ok,Nat.mul_two]
  rw [total_add,shift_sum] at he
  change total f = _
  omega

theorem row_total {P : Word r → Prop} (hp : Sub P) :
    total (row P) = 2^r * (sizeOfSet P + 1) := by
  unfold row
  rw [total_swap (fun v z => mark (P z) * (2 * ok (dot v z)))]
  conv => rhs; rw [← singleton (zero r)]
  unfold sizeOfSet
  rw [← total_add,← total_scale]
  apply congrArg total
  funext z
  rw [total_scale,orthogonal]
  by_cases hz : z = zero r
  · subst z
    have h := (iszero_iff (zero r)).mpr rfl
    simp [h,hp.z,ok,mark,Nat.mul_two]
  have hn : iszero z = false := by
    cases hs : iszero z
    · rfl
    exact (hz ((iszero_iff z).mp hs)).elim
  simp [Ne.symm hz,hn,ok,Nat.mul_comm,mark]

/-- The size of an arbitrary subspace times that of any orthogonal
    subspace is at most the size of the space. -/
theorem orthogonal_dim {P Q : Word r → Prop} (hp : Sub P) (hq : Sub Q)
    (orth : ∀ v z, Q v → P z → dot v z = false) :
    dimS P + dimS Q ≤ r := by
  have per (v : Word r) : sizeOfSet P + sizeOfSet P * mark (Q v) ≤ row P v := by
    by_cases hv : Q v
    · rw [row_flat v (fun z hz => orth v z hv hz)]
      simp [mark,hv]
    simp only [mark,hv,↓reduceIte,Nat.mul_zero,Nat.add_zero]
    by_cases h : ∀ z, P z → dot v z = false
    · rw [row_flat v h]; omega
    obtain ⟨z,hz⟩ := Classical.not_forall.mp h
    have inP : P z := Classical.byContradiction fun neg => hz (fun x => (neg x).elim)
    have one : dot v z = true := by
      cases el : dot v z
      · exact (hz (fun _ => el)).elim
      · rfl
    rw [row_balanced hp v z inP one]
    exact Nat.le_refl _
  have h := total_mono per
  rw [total_add,total_const,total_scale,row_total hp,Nat.mul_add,Nat.mul_one] at h
  have he : sizeOfSet P * sizeOfSet Q ≤ 2^r := Nat.le_of_add_le_add_left h
  rw [(dimS_spec hp).2,(dimS_spec hq).2,← Nat.pow_add] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

/-- The supplied maps are linear parts of the four projections.
    Offsets are absorbed into the target seed or the guard values. -/
structure Flat (m w d r : Nat) where
  W : Word m → Word w
  X : Word m → Word d
  U : Word m → Word r
  V : Word m → Word r
  Wlin : Lin W
  Xlin : Lin X
  Ulin : Lin U
  Vlin : Lin V
  faithful : ∀ a, W a = zero w → X a = zero d →
    U a = zero r → V a = zero r → a = zero m

variable (A : Flat m w d r) (f : Word m → Bool)

noncomputable def wRank := dimS (project (all m) A.W)
def fiber := trim (all m) A.W
def pure := trim (fixedDiff f) A.W

theorem fiber_sub : Sub (fiber A) := trim_sub (all_sub m) A.Wlin
theorem pure_sub : Sub (pure A f) := trim_sub (fixed_sub f) A.Wlin

theorem fiber_balance : dimS (fiber A) + wRank A = m := by
  exact (rank_nullity (all_sub m) A.Wlin).trans (all_dim m)

theorem pure_balance :
    dimS (fixedDiff f) ≤ dimS (pure A f) + wRank A :=
  projected_bound (fixed_sub f) A.Wlin

/-- The joint projection to U,V can lose at most d directions
    on any subspace in a single W-fiber. -/
theorem pair_loss {P : Word m → Prop} (hp : Sub P) (pureW : ∀ u, P u → A.W u = zero w) :
    dimS P ≤ d + dimS (project P A.U) + dimS (project (trim P A.U) A.V) := by
  have h1 := rank_nullity hp A.Ulin
  have h2 := rank_nullity (trim_sub hp A.Ulin) A.Vlin
  have h3 := injective_bound (trim_sub (trim_sub hp A.Ulin) A.Vlin) A.Xlin (by
    intro u hu x0
    exact A.faithful u (pureW u hu.1.1) x0 hu.1.2 hu.2)
  omega

theorem fiber_size : dimS (fiber A) ≤ d + 2*r := by
  have hm := pair_loss A (fiber_sub A) (fun _ hu => hu.2)
  have h1 := (dimS_spec (project_sub (fiber_sub A) A.Ulin)).1
  have h2 := (dimS_spec (project_sub (trim_sub (fiber_sub A) A.Ulin) A.Vlin)).1
  omega

/-- Invalidity is witnessed on a single fiber. There is no restriction
    on the Boolean output away from that fiber. -/
def Invalid : Prop :=
  ∃ a : Word m, ∃ u v : Word r, ∀ y, A.W y = zero w →
    f (xorWord a y) = dot (xorWord u (A.U y)) (xorWord v (A.V y))

theorem dot_both (a b c d' : Word r) :
    dot (xorWord a b) (xorWord c d') =
      (dot a c ^^ dot a d' ^^ dot b c ^^ dot b d') := by
  have left (x y z : Word r) : dot (xorWord x y) z = (dot x z ^^ dot y z) := by
    rw [dot_comm,dot_xor,dot_comm z x,dot_comm z y]
  rw [left,dot_xor,dot_xor]
  simp

theorem guard_cross (u v x y s t : Word r)
    (he : (dot (xorWord u (xorWord x s)) (xorWord v (xorWord y t)) ^^
        dot (xorWord u s) (xorWord v t)) =
      (dot (xorWord u x) (xorWord v y) ^^ dot u v)) :
    dot x t = dot s y := by
  have h1 (a b c : Word r) : xorWord a (xorWord b c) = xorWord (xorWord a b) c :=
    (assoc a b c).symm
  rw [h1,h1,dot_both,dot_both u s v t] at he
  have left (a b c : Word r) : dot (xorWord a b) c = (dot a c ^^ dot b c) := by
    rw [dot_comm,dot_xor,dot_comm c a,dot_comm c b]
  rw [left u x t,dot_xor s v y] at he
  have bit : ∀ a b c d f g i : Bool,
    (a ^^ (b ^^ f) ^^ (c ^^ g) ^^ d ^^ (i ^^ b ^^ c ^^ d)) = (a ^^ i) → f = g := by
    decide
  exact bit _ _ _ _ _ _ _ he

theorem invalid_pairing (bad : Invalid A f) (u v : Word m)
    (hu : pure A f u) (hv : fiber A v) :
    dot (A.U u) (A.V v) = dot (A.U v) (A.V u) := by
  obtain ⟨a,x,y,bad⟩ := bad
  have he := (hu.1 (xorWord a v)).trans (hu.1 a).symm
  have h : A.W (xorWord u v) = zero w := by rw [A.Wlin.add,hu.2,hv.2,selfAdd]
  have h0 : f a = dot x y := by
    simpa [A.Ulin.z,A.Vlin.z] using bad (zero m) A.Wlin.z
  unfold deriv at he
  rw [assoc,comm v u,bad _ h,bad _ hv.2,bad _ hu.2,h0,A.Ulin.add,A.Vlin.add] at he
  exact guard_cross _ _ _ _ _ _ he

/-- The two crossed pairs of subspaces are orthogonal. Counting them
    separately accounts for the entire 2r-bit nondegenerate guard. -/
theorem invalid_pure (bad : Invalid A f) :
    dimS (pure A f) + dimS (fiber A) ≤ 2*d + 2*r := by
  have b1 := pair_loss A (pure_sub A f) (fun _ hu => hu.2)
  have b2 := pair_loss A (fiber_sub A) (fun _ hu => hu.2)
  have o1 := orthogonal_dim
    (project_sub (trim_sub (fiber_sub A) A.Ulin) A.Vlin)
    (project_sub (pure_sub A f) A.Ulin) (by
      rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      rw [invalid_pairing A f bad u v hu hv.1,hv.2,dot_zero])
  have o2 := orthogonal_dim
    (project_sub (trim_sub (pure_sub A f) A.Ulin) A.Vlin)
    (project_sub (fiber_sub A) A.Ulin) (by
      rintro _ _ ⟨v,hv,rfl⟩ ⟨u,hu,rfl⟩
      rw [← invalid_pairing A f bad u v hu.1 hv,hu.2,dot_zero])
  omega

theorem invalid_score (bad : Invalid A f) :
    TagScore.score f ≤ 2 * wRank A + 2*d + 2*r := by
  have := invalid_pure A f bad
  have := pure_balance A f
  have := fiber_balance A
  unfold TagScore.score
  omega

def target (w d r p : Nat) := 2 * (w - 3*p) + d + 4*r

theorem invalid_strict (bad : Invalid A f) (guard : 6*p+d < 2*r) :
    TagScore.score f < target w d r p := by
  have upper := invalid_score A f bad
  have hW : wRank A ≤ w := (dimS_spec (project_sub (all_sub m) A.Wlin)).1
  unfold target
  omega

theorem double_strict (two : wRank A + 4*p ≤ w+1) (pad : d+2 < 2*p) :
    TagScore.score f < target w d r p := by
  have := fiber_size A
  have := fiber_balance A
  have := (dimS_spec (fixed_sub f)).1
  unfold target TagScore.score
  omega

/-- At a single tag, parameterizing the X-projection may lose at most
    the retained W rank and the two independent guard widths. -/
theorem normal_loss {L : Word m → Word n} (hl : Lin L)
    (hx : ∀ a, L a = zero n → A.X a = zero d) :
    m ≤ n + wRank A + 2*r := by
  have h0 := trim_sub (all_sub m) hl
  have h1 := trim_sub h0 A.Wlin
  have h2 := trim_sub h1 A.Ulin
  have b1 := rank_bound (all_sub m) hl
  rw [all_dim] at b1
  have b2 := projected_bound h0 A.Wlin
  have b3 := rank_bound h1 A.Ulin
  have b4 := injective_bound h2 A.Vlin (by
    intro a ha hv
    exact A.faithful a ha.1.2 (hx a ha.1.1.2) ha.2 hv)
  unfold wRank
  omega

theorem factor_directions (g : Word n → Bool) {L : Word m → Word n}
    (hl : Lin L) (onto : ∀ z, ∃ x, L x = z) (hf : f = fun a => g (L a)) :
    dimS (fixedDiff f) + n ≤ m + dimS (fixedDiff g) := by
  have h1 := rank_nullity (fixed_sub f) hl
  have h2 := rank_nullity (all_sub m) hl
  have e : project (all m) L = all n := by
    funext y
    obtain ⟨x,hx⟩ := onto y
    exact propext ⟨fun _ => trivial, fun _ => ⟨x,trivial,hx.symm⟩⟩
  rw [e,all_dim,all_dim] at h2
  have b1 := dim_subset (trim_sub (fixed_sub f) hl) (trim_sub (all_sub m) hl)
    (fun _ ha => ⟨trivial,ha.2⟩)
  have b2 := dim_subset (project_sub (fixed_sub f) hl) (fixed_sub g) (by
    rintro _ ⟨u,hu,rfl⟩ z
    obtain ⟨x,rfl⟩ := onto z
    simpa [hf,deriv,hl.add,hl.z] using hu x)
  omega

theorem normal_score (g : Word n → Bool) {L : Word m → Word n}
    (hl : Lin L) (hx : ∀ a, L a = zero n → A.X a = zero d)
    (onto : ∀ z, ∃ x, L x = z) (hf : f = fun a => g (L a)) :
    TagScore.score f ≤ TagScore.score g + 2 * wRank A + 4*r := by
  have h1 := normal_loss A hl hx
  have h2 := factor_directions f g hl onto hf
  unfold TagScore.score
  omega

variable {h q : Nat}

/-- A good selector flat lives in the prescribed tag slice. The seed
    projection g has absorbed its affine offset into its Boolean table.
    The local tests are precisely those of Slice.TagScore. -/
structure Normal (p h q : Nat) (L : Word m → Word n) (g : Word n → Bool) : Prop where
  capacity : wRank A + 3*p ≤ w
  linear : Lin L
  onto : ∀ z, ∃ x, L x = z
  kernel : ∀ a, L a = zero n → A.X a = zero d
  factor : f = fun a => g (L a)
  local_tests : TagScore.Local h q g

def SeedEquality (q : Nat) (g : Word n → Bool) : Prop :=
  TagScore.score g = 6*q ∧
  ((n = 6*q ∧ dimS (fixedDiff g) = 0) ∨
   (∃ a b : Piece n, g = board [a,b] ∧ Saturated (2*q) q a b))

theorem normal_tight {L : Word m → Word n} {g : Word n → Bool}
    (hg : Normal A f p h q L g) (hh : 2 ≤ h) (hq : 2*h ≤ q) (hd : d = 6*q) :
    TagScore.score f ≤ target w d r p ∧
    (TagScore.score f = target w d r p →
      wRank A + 3*p = w ∧ m = n + wRank A + 2*r ∧ SeedEquality q g) := by
  have cap := hg.capacity
  have n0 := normal_loss A hg.linear hg.kernel
  have n1 := normal_score A f g hg.linear hg.kernel hg.onto hg.factor
  have n2 := factor_directions f g hg.linear hg.onto hg.factor
  obtain ⟨upper,tight⟩ := TagScore.classify g hh hq hg.local_tests
  unfold target
  refine ⟨by omega,?_⟩
  intro eq
  have eg : TagScore.score g = 6*q := by omega
  have dm : m = n + wRank A + 2*r := by
    unfold TagScore.score at eq eg
    omega
  exact ⟨by omega,dm,eg,tight eg⟩

/-- Invalidity, the two-tag projection loss, or factorization through
    a single good tag. The geometry supplies this disjunction separately. -/
inductive Cases (p h q : Nat) : Prop
  | invalid (bad : Invalid A f)
  | double (two : wRank A + 4*p ≤ w+1)
  | single (n : Nat) (L : Word m → Word n) (g : Word n → Bool)
      (normal : Normal A f p h q L g)

/-- Only a full-capacity selector and a saturated seed flat can attain
    the target. The good-seed classifier applies without re-assuming its
    conclusion. The total guard width is t = 2*r. -/
theorem classify (hc : Cases A f p h q)
    (guard : 6*p+d < 2*r) (pad : d+2 < 2*p)
    (hh : 2 ≤ h) (hq : 2*h ≤ q) (hd : d = 6*q) :
    TagScore.score f ≤ target w d r p ∧
    (TagScore.score f = target w d r p →
      wRank A + 3*p = w ∧
      ∃ (n : Nat) (L : Word m → Word n) (g : Word n → Bool),
        Normal A f p h q L g ∧ m = n + wRank A + 2*r ∧ SeedEquality q g) := by
  cases hc with
  | invalid bad =>
    have lt := invalid_strict A f bad guard
    exact ⟨Nat.le_of_lt lt, fun eq => (Nat.ne_of_lt lt eq).elim⟩
  | double two =>
    have lt := double_strict A f two pad
    exact ⟨Nat.le_of_lt lt, fun eq => (Nat.ne_of_lt lt eq).elim⟩
  | single n L g normal =>
    obtain ⟨upper,eq⟩ := normal_tight A f normal hh hq hd
    refine ⟨upper,?_⟩
    intro hit
    obtain ⟨cap,dm,tight⟩ := eq hit
    exact ⟨cap,n,L,g,normal,dm,tight⟩


/-- A selector of codimension strictly greater than 3p+d/2 can be
    excluded without knowing whether the seed passes every challenge. -/
theorem thin_strict (thin : 2 * wRank A + 6*p + d < 2*w) :
    TagScore.score f < target w d r p := by
  have := fiber_size A
  have := fiber_balance A
  have := (dimS_spec (fixed_sub f)).1
  unfold target TagScore.score
  omega

/-- A form of classification allowing an additional selector restriction.
    It is enough to provide the geometric cases at sufficiently high rank. -/
theorem classify_large (hc : 2*w ≤ 2 * wRank A + 6*p + d → Cases A f p h q)
    (guard : 6*p+d < 2*r) (pad : d+2 < 2*p)
    (hh : 2 ≤ h) (hq : 2*h ≤ q) (hd : d = 6*q) :
    TagScore.score f ≤ target w d r p ∧
    (TagScore.score f = target w d r p →
      wRank A + 3*p = w ∧
      ∃ (n : Nat) (L : Word m → Word n) (g : Word n → Bool),
        Normal A f p h q L g ∧ m = n + wRank A + 2*r ∧ SeedEquality q g) := by
  by_cases large : 2*w ≤ 2 * wRank A + 6*p + d
  · exact classify A f (hc large) guard pad hh hq hd
  have lt := thin_strict A f (p := p) (by omega)
  exact ⟨Nat.le_of_lt lt, fun eq => (Nat.ne_of_lt lt eq).elim⟩

end Slice.SeedGuard
