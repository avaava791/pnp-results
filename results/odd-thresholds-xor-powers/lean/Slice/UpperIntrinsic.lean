import Slice.ResidualParity
import Slice.CounterFamily
import Slice.Sharp

/-!
The finite odd upper estimate stated for the actual two optima. The
reference maximum supplies the local score bound by an explicit pair
construction. No graph or selector hypotheses are used.
-/
namespace Slice.UpperIntrinsic
open Slice.Block Slice.Certificate Slice.Sharp Slice.SeedGuard
open Slice.ResidualParity Slice.Multiplicity Slice.CounterFamily

variable {D m n k K : Nat} {f : Word D → Bool} {fixed : Bool}

/-- A translated projection and its constant-difference space give an
    actual two-copy witness of exactly the projection's score. -/
theorem pair_chart (f : Word D → Bool) (x : Word D) {P : Word D → Prop}
    (hp : Block.Sub P) :
    ExistsDim f false 2 (weightOf (fun y => f (xorWord x y)) P) := by
  let F := fun y => f (xorWord x y)
  let J := Directions F P
  have hj : Block.Sub J := directions_sub F hp
  obtain ⟨r,u,hu,eq,iu,pu⟩ := Section.basis hp
  obtain ⟨s,v,hv,ed,iv,pv⟩ := Section.basis hj
  have dim : weightOf F P = r+s := by unfold weightOf; rw [eq,ed]
  change ExistsDim f false 2 (weightOf F P)
  rw [dim]
  let U := fun t : Word (r+s) => u (back s t)
  let V := fun t : Word (r+s) => v (front r s t)
  let W := fun t => xorWord (U t) (V t)
  have lu : Lin U := Realize.compose (Realize.back_lin r s) hu
  have lv : Lin V := Realize.compose (Realize.front_lin r s) hv
  have lw : Lin W := ⟨by simp [W,lu.z,lv.z],by
    intro a b; simp only [W,lu.add,lv.add]; exact shuffle _ _ _ _⟩
  let b : Piece (r+s) := ⟨D,1,U,F,lu⟩
  let c : Piece (r+s) := ⟨D,1,W,F,lw⟩
  have pair (y) : pairFlat P J (U y) (W y) := by
    have hi : P (U y) := (pu _).mpr ⟨_,rfl⟩
    have hd : J (V y) := (pv _).mpr ⟨_,rfl⟩
    exact ⟨hi,hp.add hi hd.1,by unfold W; rw [← assoc,selfAdd,zeroAdd]; exact hd⟩
  refine ⟨[b,c],rfl,?_,?_,?_,by simp⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨U,lu,x,rfl⟩
    · exact ⟨W,lw,x,rfl⟩
  · intro t ht
    have zeroU : U t = zero D := ht b (by simp)
    have zeroW : W t = zero D := ht c (by simp)
    simp only [W,zeroU,zeroAdd] at zeroW
    exact Realize.joint_zero t (iv _ zeroW) (iu _ zeroU)
  · have add (a y) : board [b,c] (xorWord a y) = (board [b,c] a ^^ board [b,c] y) := by
      simp only [board,b,c,Bool.xor_false,lu.add,lw.add]
      exact pair_affine hp hj (fun _ h => h.1) (fun _ _ h k => k.2 _ h) (pair a) (pair y)
    intro a y t
    simp only [mixed,deriv,add]
    cases board [b,c] t <;> cases board [b,c] a <;> cases board [b,c] y <;> rfl

theorem limit_of_max (ref : MaxAt f false 2 K) : Limit f K :=
  fun x _ hp => ref.2 _ (pair_chart f x hp)

theorem pair_range (ref : MaxAt f false 2 K) : D ≤ K ∧ K ≤ 2*D := by
  have b := limit_of_max ref (zero D) _ (all_sub D)
  unfold weightOf at b
  rw [all_dim] at b
  have top : Limit f (2*D) := by
    intro x P hp
    have := (dimS_spec hp).1
    have := (dimS_spec (directions_sub (fun y => f (xorWord x y)) hp)).1
    unfold weightOf
    omega
  exact ⟨by omega,cap top ref.1⟩

/-- Derive evenness of the reference optimum, the corresponding cost,
    and optimality of the n-fold witness without assuming a rate. -/
theorem rate (first : First f fixed n) :
    ∃ k, MaxAt f false 2 (2*k) ∧ MaxAt f fixed n (n*k) ∧
      D ≤ 2*k ∧ k ≤ D ∧ Limit f (2*k) ∧
      (∀ j, j%2=1 → T f k fixed j → n ≤ j) := by
  obtain ⟨odd,⟨m,t,ref,opt,eq⟩,least⟩ := first
  have ev := congrArg (fun y => y%2) eq
  simp only [Nat.mul_mod 2 m 2,Nat.mul_mod n t 2,odd] at ev
  have et : t = 2*(t/2) := by omega
  let k := t/2
  have ref' : MaxAt f false 2 (2*k) := et ▸ ref
  have refT := (witness_iff_max (limit_of_max ref')).mpr ref'
  have em : m = n*k := by
    change t = 2*k at et
    rw [et,Nat.mul_left_comm] at eq
    omega
  have rg := pair_range ref'
  exact ⟨k,ref',em ▸ opt,rg.1,by omega,limit_of_max ref',
    fun j h t => least j h ((witness_iff_equality (limit_of_max ref') refT).mp t)⟩


/-- All directions of constant first difference actually occur as
    one-copy directions at equality. -/
theorem pure_head (lim : Limit f K) (b : Piece m) (bs : List (Piece m))
    (cp : ∀ c ∈ b::bs, Copy f c) (faith : faithful (b::bs))
    (aff : flatOutput (b::bs)) (big : (b::bs).length*K ≤ 2*m) :
    reach b bs = Directions b.f (reach b []) := by
  have inc : ∀ u, reach b bs u → Directions b.f (reach b []) u :=
    fun u hu => ⟨TagScore.reach_mono b bs u hu,
      fun v hv => on_cut [] bs b aff v u hv hu⟩
  have eq := tight_head lim b bs cp faith aff big
  have t := telescope lim [b] bs (fun c hc => cp c (by simp [hc])) aff
  have z := faithful_dim _ faith
  have e₁ := rank_step b bs
  have e₂ := TagScore.endpoint_balance b
  unfold TagScore.endpoint at e₂
  change m + dimS (vanish [b]) ≤ dimS (vanish bs) + dimS (vanish (b::bs)) + bs.length*K at t
  rw [List.length_cons,Nat.succ_mul] at big
  unfold weightOfCopy weightOf at eq
  have h := dim_subset (reach_sub b bs) (directions_sub b.f (reach_sub b [])) inc
  have back := TagScore.same_space (reach_sub b bs) (directions_sub b.f (reach_sub b []))
    inc (by omega)
  exact funext (fun u => propext ⟨inc u,back u⟩)

theorem board_at_zero (bs : List (Piece m)) {x : Word m} (hx : vanish bs x) :
    board bs x = board bs (zero m) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [board,board,hx b (by simp),b.lin.z,ih (fun c hc => hx c (by simp [hc]))]

def Witness (f : Word D → Bool) (fixed : Bool) (bs : List (Piece m)) :=
  (∀ b ∈ bs, Copy f b) ∧ faithful bs ∧ flatOutput bs ∧
    (fixed = true → ∀ x, board bs x = board bs (zero m))

def Eligible (K : Nat) (fixed : Bool) (bs : List (Piece m)) :=
  ∀ b rest, bs.Perm (b::rest) → weightOfCopy b = K ∧
    reach b rest = Directions b.f (reach b []) ∧
    (fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d))

theorem eligible (lim : Limit f K) {bs : List (Piece m)} (hw : Witness f fixed bs)
    (big : bs.length*K ≤ 2*m) : Eligible K fixed bs := by
  intro b rest perm
  have cp : ∀ c ∈ b::rest, Copy f c := fun c hc => hw.1 c (perm.mem_iff.mpr hc)
  have inj := faithful_perm perm hw.2.1
  have aff := output_perm perm hw.2.2.1
  rw [perm.length_eq] at big
  have pure := pure_head lim b rest cp inj aff big
  refine ⟨tight_head lim b rest cp inj aff big,pure,?_⟩
  intro flag v hv
  rw [← pure] at hv
  obtain ⟨x,hx,rfl⟩ := hv
  have e := hw.2.2.2 flag x
  rw [board_perm perm,board,board,b.lin.z,board_at_zero rest hx] at e
  exact Bool.xor_left_inj.mp e

noncomputable def projectionSum (bs : List (Piece m)) :=
  (bs.map TagScore.endpoint).sum

def Minimal (f : Word D → Bool) (fixed : Bool) (bs : List (Piece m)) :=
  ∀ cs : List (Piece m), cs.length = bs.length → Witness f fixed cs →
    projectionSum bs ≤ projectionSum cs

theorem minimize {bs : List (Piece m)} (hw : Witness f fixed bs) :
    ∃ cs : List (Piece m), cs.length = bs.length ∧ Witness f fixed cs ∧ Minimal f fixed cs := by
  suffices ∀ n, ∀ us : List (Piece m), projectionSum us = n → Witness f fixed us →
      ∃ cs : List (Piece m), cs.length = us.length ∧ Witness f fixed cs ∧ Minimal f fixed cs
    from this _ bs rfl hw
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro us eq ok
    by_cases min : Minimal f fixed us
    · exact ⟨us,rfl,ok,min⟩
    unfold Minimal at min
    simp only [Classical.not_forall,Nat.not_le] at min
    obtain ⟨vs,len,good,lt⟩ := min
    obtain ⟨cs,l,w,h⟩ := ih (projectionSum vs) (by omega) vs rfl good
    exact ⟨cs,l.trans len,w,h⟩

section Pack
open scoped Classical
variable {ρ : Type} {l : ρ → Nat}

noncomputable def mass (H : ∀ a : ρ, Word (l a) → Word D) : List ρ → Word D → Nat
  | [],_ => 0
  | a::xs,y => countOut (H a) y + mass H xs y

theorem mass_sum (H : ∀ a : ρ, Word (l a) → Word D) (xs : List ρ)
    (same : ∀ a ∈ xs, l a = k) : total (mass H xs) = xs.length * 2^k := by
  induction xs with
  | nil => simp [show mass H [] = fun _ => 0 from rfl,total_const]
  | cons a xs ih =>
    rw [show mass H (a::xs) = fun y => countOut (H a) y + mass H xs y from rfl,
      total_add,mass_count,same a (by simp),ih (fun t ht => same t (by simp [ht])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem miss (H : ∀ a : ρ, Word (l a) → Word D) (xs : List ρ) (y : Word D)
    (h : ∀ a ∈ xs, ∀ x, H a x ≠ y) : mass H xs y = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mass,ih (fun t ht => h t (by simp [ht]))]
    simp [countOut,mark,h a (by simp),total_const]

theorem packed (H : ∀ a : ρ, Word (l a) → Word D) (xs : List ρ)
    (nd : xs.Nodup) (same : ∀ a ∈ xs, l a = k)
    (inj : ∀ a ∈ xs, ∀ u v, H a u = H a v → u = v)
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, ∀ u v, H a u = H b v → a = b) :
    xs.length*2^k ≤ 2^D := by
  rw [← mass_sum H xs same]
  suffices ∀ y, mass H xs y ≤ 1 by simpa [total_const] using total_mono this
  intro y
  clear same
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : ∃ u, H a u = y
    · obtain ⟨u,rfl⟩ := h
      have z := miss H xs (H a u) (fun b hb v eq =>
        fresh ((apart b (by simp [hb]) a (by simp) v u eq) ▸ hb))
      have eq (v) : (H a v = H a u) = (u = v) :=
        propext ⟨fun e => (inj a (by simp) v u e).symm,fun e => e ▸ rfl⟩
      simp only [mass,z,Nat.add_zero,countOut,eq,Slice.singleton,Nat.le_refl]
    · have no : ∀ u, H a u ≠ y := fun u e => h ⟨u,e⟩
      have t := ih tail (fun b hb => inj b (by simp [hb]))
        (fun b hb c hc => apart b (by simp [hb]) c (by simp [hc]))
      simp [mass,countOut,no,mark,total_const,t]
end Pack

variable {r u : Nat}

/-- The columns of an arbitrary binary linear map. -/
def matrix (u : Nat) : (r : Nat) → Word (u*r) → Word r → Word u
  | 0,_,_ => zero u
  | r+1,t,.cons b x =>
    xorWord (if b then front (u*r) u t else zero u) (matrix u r (back u t) x)

theorem matrix_lin (u r : Nat) (t : Word (u*r)) : Lin (matrix u r t) := by
  induction r with
  | zero => exact ⟨rfl,by intro x y; cases x; cases y; simp [matrix,xorWord]⟩
  | succ r ih =>
    refine ⟨?_,?_⟩
    · simp only [zero,matrix,Bool.false_eq_true,↓reduceIte,zeroAdd,(ih _).z]
    · intro xx yy
      cases xx; cases yy
      rename_i a x b y
      rw [xorWord,matrix,matrix,matrix,(ih _).add,shuffle]
      cases a <;> cases b <;> simp

theorem matrix_inj (u r : Nat) (t s : Word (u*r)) (e : matrix u r t = matrix u r s) :
    t = s := by
  induction r with
  | zero => cases t; cases s; rfl
  | succ r ih =>
    have hi : back u t = back u s := by
      apply ih
      funext x
      simpa [matrix] using congrFun e (.cons false x)
    have hf : front (u*r) u t = front (u*r) u s := by
      simpa [matrix,(matrix_lin u r _).z] using congrFun e (.cons true (zero r))
    exact (rejoin (d:=u*r) u t).symm.trans (by rw [hf,hi,rejoin])

def affine (u r : Nat) (t : Word (u*(r+1))) (x : Word r) :=
  xorWord (front (u*r) u t) (matrix u r (back u t) x)

theorem affine_inj (u r : Nat) (t s : Word (u*(r+1))) (e : affine u r t = affine u r s) :
    t = s := by
  have hf : front (u*r) u t = front (u*r) u s := by
    simpa [affine,(matrix_lin u r _).z] using congrFun e (zero r)
  have hi : back u t = back u s := by
    apply matrix_inj
    funext x
    have h := congrFun e x
    unfold affine at h
    rw [hf] at h
    simpa only [← assoc,selfAdd,zeroAdd] using congrArg (xorWord (front (u*r) u s)) h
  exact (rejoin (d:=u*r) u t).symm.trans (by rw [hf,hi,rejoin])

def Flat (r : Nat) (P : Word D → Prop) :=
  ∃ (a : Word D) (v : Word r → Word D), Lin v ∧
    (∀ x, v x = zero D → x = zero r) ∧ ∀ y, P y ↔ ∃ x, y = xorWord a (v x)

/-- The only ambient counting input is a code for all affine r-flats.
    This does not depend on a table, optimum, or catalogue. -/
def FlatCodes (D : Nat) :=
  ∀ r, r ≤ D → ∃ code : (Word D → Prop) → Word (2+(r+1)*(D-r)),
    ∀ P Q, Flat r P → Flat r Q → code P = code Q → P = Q

variable {ρ β : Type} {w : β → Nat} {A : ∀ b, Word (w b) → Bool} {ts : List β}

def graph (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1))) (y : Word D) :=
  ∃ x, y = xorWord C.anchor (C.embed (join (affine C.r (width w ts) t x) x))

theorem graph_inj (C : Chart f k fixed A ts) (s t : Word (C.r*(width w ts+1)))
    (he : graph C s = graph C t) : s = t := by
  apply affine_inj
  funext x
  have hx : graph C s (xorWord C.anchor (C.embed (join (affine C.r _ s x) x))) := ⟨x,rfl⟩
  rw [he] at hx
  obtain ⟨y,hy⟩ := hx
  have eq := congrArg (xorWord C.anchor) hy
  simp only [← assoc,selfAdd,zeroAdd] at eq
  have pair : join (affine C.r _ s x) x = join (affine C.r _ t y) y :=
    (xor_zero _ _).mp (C.inj _ (by rw [C.lin.add,eq,selfAdd]))
  have a := congrArg (back C.r) pair
  rw [back_join,back_join] at a
  subst y
  simpa only [front_join] using congrArg (front (width w ts) C.r) pair

theorem graph_flat (C : Chart f k fixed A ts) (t : Word (C.r*(width w ts+1))) :
    Flat (width w ts) (graph C t) := by
  let r := width w ts
  let t₀ := front (C.r*r) C.r t
  let M := matrix C.r r (back C.r t)
  have l : Lin M := matrix_lin _ _ _
  have ident : Lin (fun x : Word r => x) := ⟨rfl,fun _ _ => rfl⟩
  refine ⟨xorWord C.anchor (C.embed (join t₀ (zero r))),_,
    Realize.compose (join_lin l ident) C.lin,?_,?_⟩
  · intro x e
    exact ((join_zero _ _).mp (C.inj _ e)).2
  · intro y
    have e (x : Word r) : join (affine C.r r t x) x =
        xorWord (join t₀ (zero r)) (join (M x) x) := by
      have add {i : Nat} (a b : Word i) (c d : Word r) :
          join (xorWord a b) (xorWord c d) = xorWord (join a c) (join b d) := by
        induction a with
        | nil => cases b; rfl
        | cons _ _ ih => cases b; simp [join,xorWord,ih]
      rw [← add,zeroAdd]
      rfl
    unfold graph
    apply exists_congr
    intro x
    rw [e,C.lin.add,assoc]

def codim (D k residual : Nat) := D - ((2*k + residual)/2)

theorem shape_dimensions (C : Chart f k fixed A ts) (hd : D ≤ 2*k) (hk : k ≤ D) :
    let c := codim D k (width w ts)
    let α := 2*D-2*k
    2*c ≤ α ∧ width w ts = α - 2*c ∧ C.r = D-α+c := by
  have size := C.size
  have lim := injective_bound (all_sub _) C.lin (fun x _ => C.inj x)
  rw [all_dim] at lim
  unfold codim
  omega

/-- Geometry still needed for an arbitrary table. The decomposition
    rule is used only on a least-projection tight witness. Its input
    includes equality of the pure direction spaces and zero slopes
    when required. The disjointness condition compares whole residual
    types whenever one of their affine sections is the same flat. -/
structure Geometry (f : Word D → Bool) (fixed : Bool) (k : Nat) where
  R : Type
  B : Type
  w : B → Nat
  tables : ∀ b, Word (w b) → Bool
  pool : List R
  distinct : pool.Nodup
  parts : R → List B
  chart : ∀ t, Chart f k fixed tables (parts t)
  disjoint : ∀ a ∈ pool, ∀ b ∈ pool, ∀ s t, graph (chart a) s = graph (chart b) t → a = b
  decompose : ∀ {m} (bs : List (Piece m)), bs.length%2 = 1 → m = bs.length*k →
    Witness f fixed bs → Minimal f fixed bs → Eligible (2*k) fixed bs →
    ∃ xs : List R, xs ⊆ pool ∧ xs.length = bs.length ∧ Paired (xs.flatMap parts)

variable (G : Geometry f fixed k)

def level (a : G.R) := codim D k (width G.w (G.parts a))

theorem lift_count (codes : FlatCodes D) (hd : D ≤ 2*k) (hk : k ≤ D) :
    liftBound D (2*D-2*k) (group G.pool (level G)) := by
  intro c hc
  let α := 2*D-2*k
  let s := α-2*c
  let j := D-α+c
  obtain ⟨code,ok⟩ := codes s (by unfold s α; omega)
  let xs := G.pool.filter (fun a => decide (level G a = c))
  have mem (a) (ha : a ∈ xs) : a ∈ G.pool := (List.mem_filter.mp ha).1
  have dims (a) (ha : a ∈ xs) :
      width G.w (G.parts a) = s ∧ (G.chart a).r = j := by
    have e := of_decide_eq_true (List.mem_filter.mp ha).2
    unfold level at e
    have eq := (shape_dimensions (G.chart a) hd hk).2
    rw [e] at eq
    exact eq
  have fl (a) (ha : a ∈ xs) (t) : Flat s (graph (G.chart a) t) :=
    (dims a ha).1 ▸ graph_flat _ _
  let len : G.R → Nat := fun a => (G.chart a).r*(width G.w (G.parts a)+1)
  let H : ∀ a : G.R, Word (len a) → Word (2+(s+1)*(D-s)) :=
    fun a t => code (graph (G.chart a) t)
  have p := packed (k:=(s+1)*j) H xs (G.distinct.sublist List.filter_sublist)
    (fun a ha => by unfold len; rw [(dims a ha).1,(dims a ha).2,Nat.mul_comm])
    (fun a ha u v e => graph_inj _ _ _ (ok _ _ (fl a ha u) (fl a ha v) e))
    (fun a ha b hb u v e => G.disjoint a (mem a ha) b (mem b hb) u v
      (ok _ _ (fl a ha u) (fl b hb v) e))
  rw [Nat.pow_add 2 2] at p
  unfold group
  rw [List.countP_eq_length_filter]
  exact p

theorem repeated (max : MaxAt f fixed n (n*k)) (lim : Limit f (2*k)) (odd : n%2=1) :
    RepeatAt G.pool G.parts n := by
  obtain ⟨bs,len,cp,inj,flat,out⟩ := max.1
  obtain ⟨cs,eq,hw,min⟩ := minimize (f:=f) (fixed:=fixed) (bs:=bs) ⟨cp,inj,flat,out⟩
  have sz := eq.trans len
  have el := eligible lim hw (by rw [sz,Nat.mul_left_comm]; exact Nat.le_refl _)
  obtain ⟨xs,sub,num,pairs⟩ := G.decompose cs (by rw [sz];exact odd) (by rw [sz]) hw min el
  exact ⟨xs,sub,num.trans sz,pairs⟩

theorem parity_iff (ref : MaxAt f false 2 (2*k)) (odd : n%2=1) :
    Equality f fixed n ↔ RepeatAt G.pool G.parts n := by
  have lim := limit_of_max ref
  have ht := (witness_iff_max lim).mpr ref
  rw [← witness_iff_equality lim ht]
  exact ⟨fun h => repeated G ((witness_iff_max lim).mp h) lim odd,
    realize (fun a _ => ⟨G.chart a⟩)⟩

/-- A complete list of part coordinates, allowing duplicate columns
    so that coverage does not require any additional hypothesis. -/
def columns : List G.B := G.pool.flatMap G.parts

theorem covered : Covered G.pool G.parts (columns G) :=
  fun a ha _ hb => List.mem_flatMap.mpr ⟨a,ha,hb⟩

open Slice.OddRank

theorem odd_subset_iff [DecidableEq G.B] (ref : MaxAt f false 2 (2*k)) (odd : n%2 = 1) :
    Equality f fixed n ↔
    ∃ ys : List G.R, ys.Sublist G.pool ∧ ys.Nodup ∧ ys.length ≤ n ∧ ys.length%2 = 1 ∧
      addRows (rows G.parts (columns G) ys) = zero (columns G).length :=
  (parity_iff G ref odd).trans (odd_repeat_iff (covered G) odd)

theorem finite_rank [DecidableEq G.B] (ref : MaxAt f false 2 (2*k)) :
    (∃ j, j%2 = 1 ∧ Equality f fixed j) ↔
    rowRank (tagged (zero (columns G).length) :: (rows G.parts (columns G) G.pool).map tagged) =
      rowRank ((rows G.parts (columns G) G.pool).map tagged) := by
  rw [← odd_repeat_rank (covered G)]
  exact ⟨fun ⟨j,h,e⟩ => ⟨j,h,(parity_iff G ref h).mp e⟩,
    fun ⟨j,h,e⟩ => ⟨j,h,(parity_iff G ref h).mpr e⟩⟩

theorem least_subset [DecidableEq G.B] (ref : MaxAt f false 2 (2*k))
    (first : First f fixed n) :
    (∃ ys : List G.R, ys.Sublist G.pool ∧ ys.Nodup ∧ ys.length = n ∧
      addRows (rows G.parts (columns G) ys) = zero (columns G).length) ∧
    (∀ ys : List G.R, ys.Sublist G.pool → ys.length%2 = 1 →
      addRows (rows G.parts (columns G) ys) = zero (columns G).length → n ≤ ys.length) ∧
    n ≤ rowRank ((rows G.parts (columns G) G.pool).map tagged) := by
  have ok := (parity_iff G ref first.1).mp first.2.1
  have least (j) (odd : j%2=1) (h : RepeatAt G.pool G.parts j) :=
    first.2.2 j odd ((parity_iff G ref odd).mpr h)
  obtain ⟨w,minimum⟩ := minimum_odd (covered G) first.1 ok least
  obtain ⟨ys,sub,_,odd,le,hz⟩ := rank_subset (covered G) ⟨n,first.1,ok⟩
  exact ⟨w,minimum,Nat.le_trans (minimum ys sub odd hz) le⟩

include G in
theorem first_bound (codes : FlatCodes D) (first : First f fixed n)
    (ref : MaxAt f false 2 (2*k)) :
    (2*D-2*k)%2=0 ∧ 2*D-2*k ≤ D ∧
    n < 8*2^((2*D-2*k+1)^2 / 8) ∧ n < 8*2^((D+1)^2 / 8) := by
  have rg := pair_range ref
  have hd := rg.1
  have hk : k ≤ D := by omega
  obtain ⟨xs,sub,sz,paired⟩ := (parity_iff G ref first.1).mp first.2.1
  have lim := limit_of_max ref
  have eq := (witness_iff_max lim).mpr ref
  have chart : ResidualParity.Charts G.pool G.parts f k fixed G.tables :=
    fun a _ => ⟨G.chart a⟩
  have odd := first.1
  subst n
  refine ⟨by omega,by omega,ResidualParity.first_bound chart sub odd paired
    (fun t o h => first.2.2 t o ((witness_iff_equality lim eq).mp h))
    (alpha:=2*D-2*k) (by omega) (by omega) _ (lift_count G codes hd hk) ?_⟩
  rw [group_total]
  apply Nat.le_of_eq
  symm
  apply List.countP_eq_length.mpr
  intro a _
  have bound := (shape_dimensions (G.chart a) hd hk).1
  unfold level
  exact decide_eq_true (by omega)

/-- No parity assumption on the cost, no supplied local limit, and
    no supplied threshold. Geometry is required only at the actual
    two-copy optimum when it is even. -/
theorem intrinsic (codes : FlatCodes D) (first : First f fixed n)
    (geo : ∀ k, MaxAt f false 2 (2*k) → Nonempty (Geometry f fixed k)) :
    ∃ K, MaxAt f false 2 K ∧ (2*D-K)%2=0 ∧ 2*D-K ≤ D ∧
      n < 8*2^((2*D-K+1)^2 / 8) ∧ n < 8*2^((D+1)^2 / 8) := by
  obtain ⟨k,ref,_⟩ := rate first
  obtain ⟨g⟩ := geo k ref
  exact ⟨2*k,ref,first_bound g codes first ref⟩

theorem upper (codes : FlatCodes D)
    (geo : ∀ (f : Word D → Bool) k, MaxAt f false 2 (2*k) → Nonempty (Geometry f fixed k)) :
    Upper D fixed (8*2^((D+1)^2 / 8)-1) := by
  intro f n first
  obtain ⟨_,_,_,_,_,bound⟩ := intrinsic codes first (geo f)
  omega

end Slice.UpperIntrinsic

