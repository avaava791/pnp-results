import Slice.UpperIntrinsic

/-!
An affine flat in a binary cube either projects injectively after
forgetting the leading bit, or is the full inverse image of a flat
of dimension one less. In the first case the missing bit is an affine
functional on a fixed parametrization of the image. This gives a cover
of all flats and an elementary recurrence for its length.
-/
namespace Slice.FlatCodes
open Slice.Block Slice.UpperIntrinsic Slice.SeedGuard

variable {d r s : Nat}

def image (P : Word (d+1) → Prop) (y : Word d) := ∃ b, P (.cons b y)

def vertical (Q : Word d → Prop) : Word (d+1) → Prop
  | .cons _ y => Q y

def uniqueHead (P : Word (d+1) → Prop) :=
  ∀ a b y, P (.cons a y) → P (.cons b y) → a = b

def graphBit (v : Word r → Word d) : Word (r+1) → Word (d+1) → Prop
  | .cons b a, y => ∃ x, y = Word.cons (dot a x ^^ b) (v x)

def Coord (Q : Word d → Prop) (v : Word r → Word d) :=
  (∀ y, Q y ↔ ∃ x, y = v x) ∧
  ∀ x y, v (xorWord x y) = xorWord (xorWord (v x) (v y)) (v (zero r))

theorem coords (d r : Nat) :
    ∃ V : (Word d → Prop) → Word r → Word d, ∀ Q, Flat r Q → Coord Q (V Q) := by
  apply Classical.axiomOfChoice (β:=fun _ => Word r → Word d)
    (r:=fun Q v => Flat r Q → Coord Q v)
  intro Q
  by_cases h : Flat r Q
  · obtain ⟨a,u,hu,_,span⟩ := h
    refine ⟨fun x => xorWord a (u x),fun _ => ⟨span,?_⟩⟩
    intro x y
    dsimp only
    rw [hu.add,hu.z,shuffle a (u x) a (u y),selfAdd,zeroAdd,add0,comm a]
  · exact ⟨fun _ => zero d,fun hp => (h hp).elim⟩

theorem triple {P : Word d → Prop} (hp : Flat r P) {u v w : Word d}
    (hu : P u) (hv : P v) (hw : P w) : P (xorWord (xorWord u v) w) := by
  obtain ⟨a,L,hL,_,span⟩ := hp
  obtain ⟨x,rfl⟩ := (span _).mp hu
  obtain ⟨y,rfl⟩ := (span _).mp hv
  obtain ⟨z,rfl⟩ := (span _).mp hw
  apply (span _).mpr
  refine ⟨xorWord (xorWord x y) z,?_⟩
  rw [hL.add,hL.add,shuffle a (L x) a (L y),selfAdd,zeroAdd,← assoc,comm _ a,assoc]

/-- The chart of the projected flat is fixed once per image, even if
    the original flat was supplied with entirely different coordinates. -/
theorem as_graph {P : Word (d+1) → Prop} (hp : Flat r P) (uniq : uniqueHead P)
    {v : Word r → Word d} (chart : Coord (image P) v) :
    ∃ t, P = graphBit v t := by
  have h : ∀ x, ∃ b, P (.cons b (v x)) :=
    fun x => (chart.1 _).mpr ⟨x,rfl⟩
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice h
  have add (x y : Word r) : Diff F x y := by
    have t := triple hp (hF x) (hF y) (hF (zero r))
    rw [xorWord,xorWord,← chart.2] at t
    exact uniq _ _ _ (hF _) t
  obtain ⟨a,ha⟩ := extend_slope (f:=F) (all_sub r) (fun x y _ _ => add x y)
  have value (x) : (dot a x ^^ F (zero r)) = F x := by
    rw [ha x trivial]
    cases F x <;> cases F (zero r) <;> rfl
  refine ⟨.cons (F (zero r)) a,?_⟩
  funext y
  rw [graphBit]
  simp only [value]
  apply propext
  constructor
  · intro hy
    cases y with
    | cons b y =>
      obtain ⟨x,rfl⟩ := (chart.1 y).mp ⟨b,hy⟩
      exact ⟨x,by rw [uniq b (F x) _ hy (hF x)]⟩
  · rintro ⟨x,rfl⟩
    exact hF x

theorem image_eq {P : Word (d+1) → Prop} {a : Word (d+1)} {L : Word r → Word (d+1)}
    (span : ∀ y, P y ↔ ∃ x, y = xorWord a (L x)) (y : Word d) :
    image P y ↔ ∃ x, y = xorWord (back 1 a) (back 1 (L x)) := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨x,e⟩ := (span _).mp hb
    refine ⟨x,?_⟩
    have h := congrArg (back (d:=d) 1) e
    rw [(Realize.back_lin d 1).add] at h
    exact h
  · rintro ⟨x,rfl⟩
    rw [← (Realize.back_lin d 1).add]
    have h := (span _).mpr ⟨x,rfl⟩
    generalize xorWord a (L x) = z at *
    cases z with
    | cons b z => exact ⟨b,h⟩

/-- A flat projects either to a flat of the same dimension, with a
    single leading bit per point, or to a flat of dimension r−1 with
    both leading bits available at every point. -/
theorem split {P : Word (d+1) → Prop} (hp : Flat r P) :
    (Flat r (image P) ∧ uniqueHead P) ∨
    (0 < r ∧ Flat (r-1) (image P) ∧ P = vertical (image P)) := by
  obtain ⟨a,L,lin,inj,span⟩ := hp
  let T := fun x => back 1 (L x)
  have ht : Lin T := Realize.compose lin (Realize.back_lin d 1)
  have h := image_eq span
  by_cases hi : ∀ x, T x = zero d → x = zero r
  · left
    refine ⟨⟨back 1 a,T,ht,hi,h⟩,?_⟩
    intro b c y hb hc
    obtain ⟨u,hu⟩ := (span _).mp hb
    obtain ⟨v,hv⟩ := (span _).mp hc
    have e : xorWord (Word.cons b y) (.cons c y) = L (xorWord u v) := by
      rw [hu,hv,shuffle,selfAdd,zeroAdd,lin.add]
    have ne : T (xorWord u v) = zero d := by
      unfold T
      rw [← e,xorWord,selfAdd]
      rfl
    have eq := (xor_zero _ _).mp (hi _ ne)
    subst v
    exact (Word.cons.inj (hu.trans hv.symm)).1
  · right
    have ne : ∃ x, T x = zero d ∧ x ≠ zero r := by
      apply Classical.byContradiction
      intro no
      exact hi (fun x hx => Classical.byContradiction (fun h => no ⟨x,hx,h⟩))
    obtain ⟨x,hx,nx⟩ := ne
    have sub := trim_sub (all_sub r) ht
    have lo := dim_of_nonzero sub (r:=x) ⟨trivial,hx⟩ nx
    have up := injective_bound sub (Realize.compose lin (Realize.front_lin d 1))
      (fun y hy he => inj _ (Realize.joint_zero _ he hy.2))
    obtain ⟨n,v,z,hv,iv,_,onto,fac⟩ := Layers.coordinates ht
    have im : project (all r) T = project (all n) v := by
      funext y
      apply propext
      constructor
      · rintro ⟨u,_,rfl⟩
        exact ⟨z u,trivial,fac u⟩
      · rintro ⟨w,_,rfl⟩
        obtain ⟨u,rfl⟩ := onto w
        exact ⟨u,trivial,(fac u).symm⟩
    have rank := rank_nullity (all_sub r) ht
    rw [im,Layers.image_dim hv iv (all_sub n),all_dim,all_dim] at rank
    have nr : n = r-1 := by omega
    refine ⟨by omega,?_,?_⟩
    · rw [← nr]
      refine ⟨back 1 a,v,hv,iv,?_⟩
      intro y
      rw [h]
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨z u,congrArg _ (fac u)⟩
      · rintro ⟨w,rfl⟩
        obtain ⟨u,rfl⟩ := onto w
        exact ⟨u,congrArg _ (fac u).symm⟩
    · have hL : L x = .cons true (zero d) := by
        have nz : L x ≠ zero (d+1) := fun he => nx (inj x he)
        unfold T at hx
        generalize L x = u at *
        cases u with
        | cons b u =>
          change u = zero d at hx
          subst u
          cases b
          · exact (nz rfl).elim
          · rfl
      funext y
      cases y with
      | cons b y =>
        apply propext
        refine ⟨fun hy => ⟨b,hy⟩,?_⟩
        rintro ⟨c,hc⟩
        by_cases eq : b = c
        · rw [eq]; exact hc
        obtain ⟨w,hw⟩ := (span _).mp hc
        apply (span _).mpr
        refine ⟨xorWord w x,?_⟩
        rw [lin.add,← assoc,← hw,hL,xorWord,add0]
        cases b <;> cases c <;> first | contradiction | rfl

theorem full {P : Word d → Prop} (hp : Flat d P) : P = all d := by
  obtain ⟨a,L,hL,inj,span⟩ := hp
  have onto := TagScore.same_space (project_sub (all_sub d) hL) (all_sub d)
    (fun _ _ => trivial) (Layers.image_dim hL inj (all_sub d))
  funext y
  apply propext
  refine ⟨fun _ => trivial,?_⟩
  intro _
  obtain ⟨x,_,e⟩ := onto (xorWord a y) trivial
  exact (span y).mpr ⟨x,by rw [← e,← assoc,selfAdd,zeroAdd]⟩

/-- For codimension s ≥ 1 the normalized bound is 4(1−2⁻ˢ).
    Keeping this slack makes the induction close with no loss. -/
def budget (r s : Nat) :=
  if s=0 then 1 else 4*(2^s-1)*2^(r*s)

theorem budget_bound (r s : Nat) : budget r s ≤ 2^(2+(r+1)*s) := by
  unfold budget
  split
  · exact Nat.two_pow_pos _
  · rw [Nat.succ_mul r s,Nat.pow_add,Nat.pow_add 2 (r*s),Nat.mul_comm (2^(r*s)),
      ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))

theorem budget_step (r s : Nat) :
    budget (r+1) s * 2^(r+2) + budget r (s+1) ≤ budget (r+1) (s+1) := by
  by_cases h : s=0
  · subst s
    simp [budget,Nat.pow_add]
    omega
  have e : budget (r+1) s * 2^(r+2) + budget r (s+1) + 4*2^(r*(s+1)) =
      budget (r+1) (s+1) := by
    simp only [budget,ite_eq_right h,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_mul r,
      Nat.mul_succ r s,Nat.pow_add,Nat.pow_one]
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos s)
    rw [hn,show 1+n-1 = n by omega,show (1+n)*2-1 = 1+2*n by omega]
    grind
  omega

theorem budget_zero (s : Nat) : budget 0 s * 2 ≤ budget 0 (s+1) := by
  by_cases h : s=0
  · subst s; decide
  · simp [budget,h,Nat.pow_succ]
    omega

def words : (k : Nat) → List (Word k)
  | 0 => [.nil]
  | k+1 => (words k).map (.cons false) ++ (words k).map (.cons true)

theorem words_length (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem mem_words (x : Word r) : x ∈ words r := by
  induction x with
  | nil => exact List.mem_cons_self
  | cons a x ih =>
    rw [words,List.mem_append]
    cases a
    · exact Or.inl (List.mem_map.mpr ⟨x,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨x,ih,rfl⟩)

def graphs (V : (Word d → Prop) → Word r → Word d) (xs : List (Word d → Prop)) :=
  xs.flatMap (fun Q => (words (r+1)).map (graphBit (V Q)))

theorem graphs_length (V : (Word d → Prop) → Word r → Word d) (xs : List (Word d → Prop)) :
    (graphs V xs).length = xs.length * 2^(r+1) := by
  induction xs with
  | nil => simp [graphs]
  | cons x xs ih =>
    simp only [graphs,List.flatMap_cons,List.length_append,List.length_map,words_length,
      List.length_cons,Nat.succ_mul] at *
    rw [ih,Nat.add_comm]

/-- A list covering all r-flats of the d-cube, small enough for the
    target encoding. No distinctness assumption is needed on the list. -/
theorem cover (d r : Nat) (le : r ≤ d) :
    ∃ xs : List (Word d → Prop), xs.length ≤ budget r (d-r) ∧
      ∀ P, Flat r P → P ∈ xs := by
  induction d generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact ⟨[all 0],by decide,fun _ hp => by rw [full hp]; exact List.mem_cons_self⟩
  | succ d ih =>
    by_cases top : r = d+1
    · subst r
      exact ⟨[all (d+1)],by simp [budget],fun _ hp => by rw [full hp]; exact List.mem_cons_self⟩
    have hr : r ≤ d := by omega
    obtain ⟨xs,hx,px⟩ := ih r hr
    obtain ⟨V,hV⟩ := coords d r
    have graph (P : Word (d+1) → Prop) (hp : Flat r P)
        (im : Flat r (image P)) (unique : uniqueHead P) : P ∈ graphs V xs := by
      obtain ⟨t,eq⟩ := as_graph hp unique (hV _ im)
      exact List.mem_flatMap.mpr ⟨image P,px _ im,List.mem_map.mpr ⟨t,mem_words t,eq.symm⟩⟩
    cases r with
    | zero =>
      refine ⟨graphs V xs,?_,?_⟩
      · rw [graphs_length]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hx) (budget_zero d)
      · intro P hp
        rcases split hp with ⟨im,unique⟩|⟨bad,_⟩
        · exact graph P hp im unique
        · omega
    | succ r =>
      obtain ⟨ys,hy,py⟩ := ih r (by omega)
      refine ⟨graphs V xs ++ ys.map vertical,?_,?_⟩
      · rw [List.length_append,graphs_length,List.length_map]
        have h := Nat.add_le_add (Nat.mul_le_mul_right (2^(r+1+1)) hx) hy
        rw [show d-r = d-(r+1)+1 by omega] at h
        rw [show d+1-(r+1) = d-(r+1)+1 by omega]
        exact Nat.le_trans h (budget_step r _)
      · intro P hp
        rw [List.mem_append]
        rcases split hp with ⟨im,unique⟩|⟨_,im,eq⟩
        · exact Or.inl (graph P hp im unique)
        · exact Or.inr (List.mem_map.mpr ⟨image P,py _ im,eq.symm⟩)

def encode : (k : Nat) → Nat → Word k
  | 0,_ => .nil
  | k+1,n => .cons (decide (n%2=1)) (encode k (n/2))

theorem encode_inj {x y k : Nat} (hx : x < 2^k) (hy : y < 2^k)
    (eq : encode k x = encode k y) : x = y := by
  induction k generalizing x y with
  | zero => simp only [Nat.pow_zero] at *; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hx hy
    rw [encode,encode,Word.cons.injEq] at eq
    have top := ih (x:=x/2) (y:=y/2) (by omega) (by omega) eq.2
    have bottom : x%2=1 ↔ y%2=1 := by
      rw [← decide_eq_true_eq (p:=x%2=1),← decide_eq_true_eq (p:=y%2=1),eq.1]
    omega

theorem of_cover {α : Type} {k : Nat} (xs : List α) (bound : xs.length ≤ 2^k) :
    ∃ code : α → Word k, ∀ x ∈ xs, ∀ y ∈ xs, code x = code y → x = y := by
  classical
  refine ⟨fun x => encode k (xs.idxOf x),?_⟩
  intro x hx y hy eq
  have a := List.idxOf_lt_length_of_mem hx
  have b := List.idxOf_lt_length_of_mem hy
  have h := encode_inj (Nat.lt_of_lt_of_le a bound) (Nat.lt_of_lt_of_le b bound) eq
  calc
    x = xs[xs.idxOf x] := (List.getElem_idxOf a).symm
    _ = xs[xs.idxOf y] := by simp only [h]
    _ = y := List.getElem_idxOf b

/-- The ambient affine-flat coding lemma holds in all widths. -/
theorem flat_codes (d : Nat) : UpperIntrinsic.FlatCodes d := by
  intro r hr
  obtain ⟨xs,len,mem⟩ := cover d r hr
  obtain ⟨code,inj⟩ := of_cover xs (Nat.le_trans len (budget_bound _ _))
  exact ⟨code,fun P Q hp hq => inj P (mem P hp) Q (mem Q hq)⟩

variable {f : Word d → Bool} {fixed : Bool} {n k : Nat}

/-- After coding, only the table-specific residual geometry
    remains in the finite upper estimate. -/
theorem intrinsic (first : CounterFamily.First f fixed n)
    (geo : ∀ k, Sharp.MaxAt f false 2 (2*k) → Nonempty (UpperIntrinsic.Geometry f fixed k)) :
    ∃ K, Sharp.MaxAt f false 2 K ∧ (2*d-K)%2=0 ∧ 2*d-K ≤ d ∧
      n < 8*2^((2*d-K+1)^2 / 8) ∧ n < 8*2^((d+1)^2 / 8) :=
  UpperIntrinsic.intrinsic (flat_codes d) first geo

theorem upper
    (geo : ∀ (f : Word d → Bool) k, Sharp.MaxAt f false 2 (2*k) →
      Nonempty (UpperIntrinsic.Geometry f fixed k)) :
    CounterFamily.Upper d fixed (8*2^((d+1)^2 / 8)-1) :=
  UpperIntrinsic.upper (flat_codes d) geo

/-- Even at width zero the set of finite odd thresholds is nonempty. -/
theorem constant_first (d : Nat) (fixed : Bool) :
    CounterFamily.First (fun _ : Word d => false) fixed 1 := by
  let f := fun _ : Word d => false
  have lim : Certificate.Limit f (2*d) := by
    intro x P hp
    have := (dimS_spec hp).1
    have := (dimS_spec (directions_sub (fun y => f (xorWord x y)) hp)).1
    unfold Certificate.weightOf
    omega
  let idLin : Lin (fun x : Word d => x) := ⟨rfl,fun _ _ => rfl⟩
  let b : Piece d := ⟨d,1,fun x => x,f,idLin⟩
  have one : Sharp.ExistsDim f fixed 1 d := by
    refine ⟨[b],rfl,?_,fun x h => h b (by simp),fun _ _ _ => rfl,fun _ _ => rfl⟩
    intro c hc
    have eq : c = b := by simpa only [List.mem_singleton] using hc
    exact ⟨_,idLin,zero d,eq⟩
  have two := pair_chart f (zero d) (all_sub d)
  have eq : Directions (fun y => f (xorWord (zero d) y)) (all d) = all d := by
    funext y
    exact propext ⟨fun _ => trivial,fun _ => ⟨trivial,fun _ _ => rfl⟩⟩
  unfold Certificate.weightOf at two
  rw [eq,all_dim,← Nat.two_mul] at two
  have ref : Sharp.MaxAt f false 2 (2*d) := ⟨two,fun _ h => Sharp.cap lim h⟩
  have opt : Sharp.MaxAt f fixed 1 d :=
    ⟨one,fun _ h => by simpa only [Nat.one_mul] using Sharp.cap lim h⟩
  exact ⟨by decide,⟨d,2*d,ref,opt,by omega⟩,fun _ h _ => by omega⟩

theorem maximum_exists (d : Nat) (fixed : Bool) :
    ∃ limit, CounterFamily.Maximum d fixed limit :=
  CounterFamily.maximum_exists (constant_first d fixed)

/-- Both sides concern the same attained maximum. The two geometric
    hypotheses are independent of the numerical estimate. -/
theorem maximum_bounds {m₀ : Nat}
    (lower : CounterFamily.Geometry m₀) (hm₀ : 1 ≤ m₀)
    (hd : 65536 ≤ d) (hd₀ : 12*m₀ ≤ d)
    (geo : ∀ (f : Word d → Bool) k, Sharp.MaxAt f false 2 (2*k) →
      Nonempty (UpperIntrinsic.Geometry f fixed k)) :
    ∃ limit, CounterFamily.Maximum d fixed limit ∧
      2^((Interpolate.choose d)^2+1)-1 ≤ limit ∧
      d^2 / 36 ≤ limit.log2 + d * (21 + 7*(d+2).log2) ∧
      d^2 ≤ 144 * limit.log2 ∧ limit < 8*2^((d+1)^2 / 8) := by
  obtain ⟨limit,maximum⟩ := maximum_exists d fixed
  obtain ⟨h₁,h₂,h₃⟩ := CounterFamily.lower_bound_of_geometry lower hm₀ hd hd₀ maximum.1
  obtain ⟨f,hf⟩ := maximum.2
  obtain ⟨_,_,_,_,_,up⟩ := intrinsic hf (geo f)
  exact ⟨limit,maximum,h₁,h₂,h₃,up⟩

end Slice.FlatCodes


