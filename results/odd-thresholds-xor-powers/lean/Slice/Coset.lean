import Slice.Projection
import Slice.Section
import Slice.Isolation
import Slice.ResidualParity

/-!
The local obstruction for arbitrary residual functions. Work in binary
coordinates and count maps between two cubes of the same dimension.
The hypothesis on a residual is a score bound on all translated flats.
A second, separate hypothesis excludes shortening a minimal projection.
-/
namespace Slice.Coset
open Slice.Block Slice.Certificate Slice.SeedGuard
open scoped Classical
variable {d r m : Nat} {g : Word d → Bool} {H I L R : Word d → Prop}

/-- Each I-direction has one slope on each coset of H. -/
def OnCosets (g : Word d → Bool) (H I : Word d → Prop) : Prop :=
  ∀ x u w, H u → I w → deriv g w (xorWord x u) = deriv g w x

/-- A codimension-t flat on which t internal directions preserve g
    must be the full space. -/
def NoShortening (g : Word d → Bool) : Prop :=
  ∀ (H I : Word d → Prop), Block.Sub H → Block.Sub I → (∀ z, I z → H z) →
    dimS H + dimS I = d → ∀ x,
    (∀ u w, H u → I w → deriv g w (xorWord x u) = false) → dimS I = 0

theorem translated_diff (x u w : Word d) :
    deriv g w (xorWord x u) = deriv g w x ↔
    Diff (fun y => g (xorWord x y)) u w := by
  simp only [deriv,Diff,add0,assoc]
  have bit : ∀ a b c e : Bool, ((a ^^ b) = (c ^^ e)) ↔ a = (b ^^ c ^^ e) := by decide
  exact bit _ _ _ _

theorem score_cap (lim : Limit g d) (hh : Block.Sub H) (hi : Block.Sub I)
    (inc : ∀ z, I z → H z) (x : Word d)
    (const : ∀ u w, H u → I w → deriv g w (xorWord x u) = deriv g w x) :
    dimS H + dimS I ≤ d := by
  have b := lim x H hh
  have sub := dim_subset hi (directions_sub (fun y => g (xorWord x y)) hh)
    (fun w hw => ⟨inc _ hw,fun u hu => (translated_diff _ _ _).mp (const u w hu hw)⟩)
  unfold weightOf at b
  omega

/-- Two cosets over the binary field form a flat. -/
def merge (H : Word d → Prop) (z v : Word d) := H v ∨ H (xorWord v z)

theorem merge_sub (hh : Block.Sub H) (z : Word d) : Block.Sub (merge H z) := by
  refine ⟨Or.inl hh.z,?_⟩
  rintro u v (hu|hu) (hv|hv)
  · exact .inl (hh.add hu hv)
  · exact .inr (by rw [assoc]; exact hh.add hu hv)
  · exact .inr (by rw [assoc,comm v z,← assoc]; exact hh.add hu hv)
  · exact .inl (by simpa only [shuffle u z v z,selfAdd,add0] using hh.add hu hv)

/-- Equal slopes force equal cosets. This holds for every Boolean g
    satisfying the score bound, with no degree or rank assumptions. -/
theorem equal_slope (lim : Limit g d) (hh : Block.Sub H) (hi : Block.Sub I)
    (inc : ∀ z, I z → H z) (size : dimS H + dimS I = d)
    (cos : OnCosets g H I) {x y : Word d}
    (eq : ∀ w, I w → deriv g w x = deriv g w y) : H (xorWord x y) := by
  let z := xorWord x y
  have larger : ∀ u, H u → merge H z u := fun _ hu => .inl hu
  have upper := score_cap lim (merge_sub hh z) hi
    (fun w hw => larger w (inc w hw)) x (by
      rintro u w (hu|hu) hw
      · exact cos x u w hu hw
      · have e : xorWord y (xorWord u z) = xorWord x u := by
          unfold z
          rw [comm u,← assoc,comm x y,← assoc,selfAdd,zeroAdd]
        exact (congrArg (deriv g w) e.symm).trans
          ((cos y _ w hu hw).trans (eq w hw).symm))
  have lower := dim_subset hh (merge_sub hh z) larger
  exact TagScore.same_space hh (merge_sub hh z) larger (by omega) z
    (.inr (by rw [selfAdd]; exact hh.z))

theorem cube_onto (F : Word r → Word r) (inj : ∀ x y, F x = F y → x = y)
    (target : Word r) : ∃ x, F x = target := by
  apply Classical.byContradiction
  intro miss
  have cap : ∀ t, countOut F t + mark (target = t) ≤ 1 := by
    intro t
    by_cases h : ∃ u, F u = t
    · obtain ⟨u,rfl⟩ := h
      have eq (v) : (F v = F u) = (u = v) :=
        propext ⟨fun e => (inj _ _ e).symm,fun e => e ▸ rfl⟩
      have ne : target ≠ F u := fun e => miss ⟨u,e.symm⟩
      simp only [countOut,eq,singleton]
      simp [mark,ne]
    · have no (u) : F u ≠ t := fun e => h ⟨u,e⟩
      simp [countOut,no,mark,total_const]
      split <;> decide
  have bound := total_mono cap
  rw [total_add,mass_count,singleton,total_const] at bound
  omega

/-- Express the slope in coordinates on I. -/
theorem slope_word (cos : OnCosets g H I) (inc : ∀ z, I z → H z)
    {B : Word r → Word d} (lin : Lin B) (inside : ∀ z, I (B z)) (x : Word d) :
    ∃ a : Word r, ∀ z, dot a z = deriv g (B z) x := by
  let F := fun z => g (xorWord x (B z))
  have aff : ∀ u v, all r u → all r v → Diff F u v := by
    intro u v _ _
    have h := (translated_diff _ _ _).mp (cos x _ _ (inc _ (inside u)) (inside v))
    simpa only [Diff,F,lin.add,lin.z] using h
  obtain ⟨a,ha⟩ := extend_slope (all_sub r) aff
  exact ⟨a,fun z => by simpa only [F,lin.z,add0,deriv] using ha z trivial⟩

/-- The complement of H and the dual of I have identical cardinality.
    The injection on slopes hits the zero functional in particular. -/
theorem zero_slope (lim : Limit g d) (hh : Block.Sub H) (hi : Block.Sub I)
    (inc : ∀ z, I z → H z) (size : dimS H + dimS I = d)
    (cos : OnCosets g H I) :
    ∃ x, ∀ u w, H u → I w → deriv g w (xorWord x u) = false := by
  obtain ⟨r,B,lin,rank,_,basis⟩ := Section.basis hi
  obtain ⟨t,U,hu,dim,ind,_⟩ := Section.complement hh
  have e : t = r := by omega
  subst t
  have inside (z) : I (B z) := (basis _).mpr ⟨z,rfl⟩
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice (fun y => slope_word cos inc lin inside (U y))
  have inj (a b) (h : F a = F b) : a = b := by
    have eq : H (xorWord (U a) (U b)) := by
      apply equal_slope lim hh hi inc size cos
      intro w hw
      obtain ⟨v,rfl⟩ := (basis w).mp hw
      rw [← hF a v,← hF b v,h]
    exact (xor_zero _ _).mp (ind _ (by rw [hu.add]; exact eq))
  obtain ⟨a,ha⟩ := cube_onto F inj (zero r)
  refine ⟨U a,?_⟩
  intro u w h₁ h₂
  rw [cos _ _ _ h₁ h₂]
  obtain ⟨z,rfl⟩ := (basis w).mp h₂
  rw [← hF a z,ha,dot_zero]

theorem obstruction (lim : Limit g d) (ns : NoShortening g)
    (hh : Block.Sub H) (hi : Block.Sub I) (inc : ∀ z, I z → H z)
    (size : d ≤ dimS H + dimS I) (cos : OnCosets g H I) : dimS I = 0 := by
  have eq := Nat.le_antisymm (score_cap lim hh hi inc (zero d) (cos _)) size
  obtain ⟨x,hx⟩ := zero_slope lim hh hi inc eq cos
  exact ns H I hh hi inc eq x hx

/-- Every nonzero first direction occurs in a nonvanishing third
    difference. Otherwise its derivative is affine, and its kernel
    gives the prohibited case with a one-dimensional I. -/
theorem third_at (lim : Limit g d) (ns : NoShortening g)
    {w : Word d} (nw : w ≠ zero d) :
    ∃ v u x, deriv (mixed g w v) u x = true := by
  apply Classical.byContradiction
  intro neg
  let F := deriv g w
  have aff : ∀ x y, Diff F x y := by
    intro x y
    have eq : mixed F y x (zero d) = false := by
      cases h : mixed F y x (zero d) with
      | false => rfl
      | true => exact (neg ⟨y,x,zero d,h⟩).elim
    unfold mixed deriv at eq
    rw [zeroAdd,zeroAdd] at eq
    have bit : ∀ a b c e : Bool, ((a ^^ b) ^^ (c ^^ e)) = false → a = (b ^^ c ^^ e) :=
      by decide
    exact bit _ _ _ _ eq
  let K : Word d → Word 1 := fun x => .cons (F x ^^ F (zero d)) .nil
  have lin : Lin K := by
    constructor
    · simp [K,zero]
    · intro x y
      unfold K
      rw [aff x y]
      simp only [xorWord,Word.cons.injEq,and_true]
      cases F x <;> cases F y <;> cases F (zero d) <;> rfl
  let P := trim (all d) K
  have hp : Block.Sub P := trim_sub (all_sub d) lin
  have perp (x) : P x ↔ F x = F (zero d) := by simp [P,trim,all,K,zero]
  have hw : P w := (perp w).mpr (by simp [F,deriv,Bool.xor_comm])
  let J := fun x => x = zero d ∨ x = w
  have hj : Block.Sub J := by
    refine ⟨Or.inl rfl,?_⟩
    rintro x y (rfl|rfl) (rfl|rfl) <;> simp [J]
  have inc : ∀ z, J z → P z := by rintro _ (rfl|rfl); exact hp.z; exact hw
  have rank := rank_bound (all_sub d) lin
  rw [all_dim] at rank
  have pos := dim_of_nonzero hj (.inr rfl) nw
  have cos : OnCosets g P J := by
    rintro x u z hu (rfl|rfl)
    · simp [deriv]
    · change F (xorWord x u) = F x
      rw [aff x u,(perp u).mp hu]
      simp
  have hz := obstruction lim ns hp hj inc (Nat.le_trans rank (Nat.add_le_add_left pos _)) cos
  omega

theorem third_nonzero (lim : Limit g d) (ns : NoShortening g) (pos : 0 < d) :
    ∃ w v u x, deriv (mixed g w v) u x = true := by
  obtain ⟨w,_,nw⟩ := dim_positive (all_sub d) (by rwa [all_dim])
  exact ⟨w,third_at lim ns nw⟩

/-- No direct sum decomposition into two positive-dimensional factors. -/
def Indecomposable (g : Word d → Bool) : Prop :=
  ∀ (L R : Word d → Prop), Block.Sub L → Block.Sub R →
    (∀ x, ∃ u v, L u ∧ R v ∧ x = xorWord u v) →
    (∀ x, L x → R x → x = zero d) →
    (∀ u v, L u → R v → Diff g u v) → dimS L = 0 ∨ dimS R = 0

def spanSum (L R : Word d → Prop) (x : Word d) : Prop := ∃ u, L u ∧ R (xorWord x u)

theorem sum_sub (hl : Block.Sub L) (hr : Block.Sub R) : Block.Sub (spanSum L R) := by
  refine ⟨⟨_,hl.z,by rw [selfAdd]; exact hr.z⟩,?_⟩
  rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
  exact ⟨_,hl.add hu hv,by rw [shuffle]; exact hr.add hx hy⟩

theorem inter_sub (hl : Block.Sub L) (hr : Block.Sub R) :
    Block.Sub (fun x => L x ∧ R x) :=
  ⟨⟨hl.z,hr.z⟩,fun hx hy => ⟨hl.add hx.1 hy.1,hr.add hx.2 hy.2⟩⟩

theorem sum_rank (hl : Block.Sub L) (hr : Block.Sub R) :
    dimS (spanSum L R) + dimS (fun x => L x ∧ R x) = dimS L + dimS R := by
  have idLin : Lin (fun x : Word d => x) := ⟨rfl,fun _ _ => rfl⟩
  have e := restricted_grow_count hl hr idLin
  change sizeOfSet (spanSum L R) * sizeOfSet (fun x => L x ∧ R x) = _ at e
  rw [(dimS_spec (sum_sub hl hr)).2,(dimS_spec (inter_sub hl hr)).2,
    (dimS_spec hl).2,(dimS_spec hr).2,← Nat.pow_add,← Nat.pow_add,Nat.add_comm (dimS R)] at e
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 e

theorem mixed_symm (g : Word d → Bool) (u v x : Word d) :
    mixed g u v x = mixed g v u x := by
  simp only [mixed,deriv,assoc,comm v u]
  have bit : ∀ a b c e : Bool, ((a ^^ b) ^^ (c ^^ e)) = ((a ^^ c) ^^ (b ^^ e)) := by decide
  exact bit _ _ _ _

theorem mixed_iff (g : Word d → Bool) (u v x : Word d) :
    mixed g u v x = false ↔ deriv g u (xorWord x v) = deriv g u x := by
  change (deriv g u (xorWord x v) ^^ deriv g u x) = false ↔ _
  simp

theorem flag_cosets (mix : ∀ u v, L u → R v → ∀ x, mixed g u v x = false) :
    OnCosets g (spanSum L R) (fun x => L x ∧ R x) := by
  rintro x y w ⟨u,hu,hv⟩ ⟨hw,hw'⟩
  have a := (mixed_iff _ _ _ _).mp ((mixed_symm g w u x).trans (mix u w hu hw' x))
  have b := (mixed_iff _ _ _ _).mp (mix w _ hw hv (xorWord x u))
  rw [shuffle,selfAdd,add0] at b
  exact b.trans a

theorem inter_inc (hr : Block.Sub R) : ∀ z, L z ∧ R z → spanSum L R z :=
  fun z hz => ⟨z,hz.1,by rw [selfAdd]; exact hr.z⟩

theorem flag_bound (lim : Limit g d) (hl : Block.Sub L) (hr : Block.Sub R)
    (mix : ∀ u v, L u → R v → ∀ x, mixed g u v x = false) :
    dimS L + dimS R ≤ d := by
  rw [← sum_rank hl hr]
  exact score_cap lim (sum_sub hl hr) (inter_sub hl hr) (inter_inc hr) (zero d)
    (flag_cosets mix _)

/-- At a tight cut, exactly one of the two reach spaces has full width
    whenever the part has positive dimension. -/
theorem dichotomy (lim : Limit g d) (ns : NoShortening g) (part : Indecomposable g)
    (hl : Block.Sub L) (hr : Block.Sub R)
    (mix : ∀ u v, L u → R v → ∀ x, mixed g u v x = false)
    (tight : d ≤ dimS L + dimS R) :
    (dimS L = d ∧ dimS R = 0) ∨ (dimS L = 0 ∧ dimS R = d) := by
  have eq := sum_rank hl hr
  have ub := flag_bound lim hl hr mix
  have small := obstruction lim ns (sum_sub hl hr) (inter_sub hl hr) (inter_inc hr)
    (by omega) (flag_cosets mix)
  have full := TagScore.same_space (sum_sub hl hr) (all_sub d)
    (fun _ _ => trivial) (by rw [all_dim]; omega)
  have split := part L R hl hr (by
    intro x
    obtain ⟨u,hu,hv⟩ := full x trivial
    exact ⟨u,_,hu,hv,by rw [comm u,cancel]⟩) (by
    intro x hx hy
    apply Classical.byContradiction
    intro ne
    have := dim_of_nonzero (inter_sub hl hr) ⟨hx,hy⟩ ne
    omega) (by
    intro u v hu hv
    have h := (mixed_iff _ _ _ _).mp ((mixed_symm g v u (zero d)).trans (mix u v hu hv _))
    simpa only [zeroAdd] using (translated_diff _ _ _).mp h)
  omega

/-- A positive-width part in an arbitrary residual splitting. -/
structure Part (b : Piece m) : Prop where
  pos : 0 < b.d
  onto : ∀ z, ∃ x, b.h x = z
  lim : Limit b.f b.d
  noCut : NoShortening b.f
  indec : Indecomposable b.f

def width (xs : List (Piece m)) := (xs.map Piece.d).sum

structure Tight (xs : List (Piece m)) : Prop where
  part : ∀ b ∈ xs, Part b
  inj : faithful xs
  aff : flatOutput xs
  size : width xs = 2*m

theorem reorder {xs ys : List (Piece m)} (h : Tight xs) (p : xs.Perm ys) : Tight ys :=
  ⟨fun b hb => h.part b (p.mem_iff.mpr hb),faithful_perm p h.inj,output_perm p h.aff,
    ((p.map Piece.d).sum_nat).symm.trans h.size⟩

theorem at_cut (pre post : List (Piece m)) (b : Piece m)
    (p : Part b) (aff : flatOutput (pre++b::post)) :
    ∀ u v, reach b pre u → reach b post v → ∀ x, mixed b.f u v x = false := by
  intro u v hu hv x
  obtain ⟨y,rfl⟩ := p.onto x
  exact mixed_on_projection pre post b aff hu hv y

theorem budget (pre xs : List (Piece m)) (parts : ∀ b ∈ xs, Part b)
    (aff : flatOutput (pre++xs)) :
    m + dimS (vanish pre) ≤ dimS (vanish xs) + dimS (vanish (pre++xs)) + width xs := by
  induction xs generalizing pre with
  | nil =>
    have h : vanish ([] : List (Piece m)) = all m := by funext x; simp [vanish,all]
    simp [h,all_dim,width]
  | cons b xs ih =>
    have p := parts b (by simp)
    have cap := flag_bound p.lim (reach_sub b pre) (reach_sub b xs) (at_cut pre xs b p aff)
    have e : pre ++ [b] ++ xs = pre ++ b::xs := by simp
    have tail := ih (pre++[b]) (fun a ha => parts _ (by simp [ha])) (by rw [e];exact aff)
    rw [e] at tail
    have := rank_step b xs
    have := rank_pre b pre
    rw [show width (b::xs) = b.d + width xs by simp [width]]
    omega

/-- Each complementary pair of lists controls a fixed block on exactly
    one side. On the other side every value remains possible. -/
theorem split (b : Piece m) (xs ys : List (Piece m)) (h : Tight (b::(xs++ys))) :
    (dimS (reach b xs) = b.d ∧ dimS (reach b ys) = 0) ∨
    (dimS (reach b xs) = 0 ∧ dimS (reach b ys) = b.d) := by
  have p := h.part b (by simp)
  have aff := (reorder h List.perm_middle.symm).aff
  apply dichotomy p.lim p.noCut p.indec (reach_sub b xs) (reach_sub b ys) (at_cut xs ys b p aff)
  have e : (b::(xs++ys)).Perm ((xs++[b])++ys) := by
    rw [List.append_assoc];exact List.perm_middle.symm
  have r := reorder h e
  have l := reorder h (List.perm_append_comm.cons b)
  have a := budget (xs++[b]) ys (fun c hc => r.part c (by simp [hc])) r.aff
  have u := budget (b::ys) xs (fun c hc => l.part c (by simp [hc])) l.aff
  rw [faithful_dim _ r.inj] at a
  rw [List.cons_append,faithful_dim _ l.inj] at u
  have eq : b.d + (width xs + width ys) = 2*m := by
    simpa [width,List.sum_append] using h.size
  have := rank_pre b xs
  have := rank_step b ys
  omega

theorem lift_value (b : Piece m) (xs : List (Piece m))
    (full : dimS (reach b xs) = b.d) (u : Word b.d) :
    ∃ x, vanish xs x ∧ u = b.h x :=
  TagScore.same_space (reach_sub b xs) (all_sub _) (fun _ _ => trivial)
    (by rw [all_dim,full]) u trivial

/-- Three lists covering the other occurrences cannot all leave the
    current part free. Only one nonzero third difference is used. -/
theorem no_cover (b : Piece m) (xs ys zs rest : List (Piece m))
    (h : Tight (b::rest)) (cx : dimS (reach b xs) = b.d)
    (cy : dimS (reach b ys) = b.d) (cz : dimS (reach b zs) = b.d)
    (cover : ∀ a ∈ rest, a ∈ xs ∨ a ∈ ys ∨ a ∈ zs) : False := by
  have p := h.part b (by simp)
  obtain ⟨u,v,w,x,test⟩ := third_nonzero p.lim p.noCut p.pos
  obtain ⟨i,hi,rfl⟩ := lift_value b xs cx u
  obtain ⟨j,hj,rfl⟩ := lift_value b ys cy v
  obtain ⟨k,hk,rfl⟩ := lift_value b zs cz w
  obtain ⟨a,rfl⟩ := p.onto x
  rw [third_isolation b rest h.aff i j k a (by
    intro t ht
    exact (cover t ht).imp (hi t) (Or.imp (hj t) (hk t)))] at test
  contradiction

/-- Shrink a controlling list to a single occurrence. -/
theorem singleton_control (b : Piece m) (xs ys : List (Piece m))
    (h : Tight (b::(xs++ys))) (blocks : dimS (reach b xs) = 0) :
    ∃ c ∈ xs, dimS (reach b [c]) = 0 := by
  induction xs generalizing ys with
  | nil =>
    have p := h.part b (by simp)
    obtain ⟨u,_,ne⟩ := dim_positive (all_sub b.d) (by rw [all_dim]; exact p.pos)
    obtain ⟨x,rfl⟩ := p.onto u
    exact (ne (narrow b [] blocks x (by simp [vanish]))).elim
  | cons c xs ih =>
    by_cases e : dimS (reach b [c]) = 0
    · exact ⟨c,by simp,e⟩
    have p := h.part b (by simp)
    have pos := p.pos
    have cy := split b (c::xs) ys h
    have cc := split b [c] (xs++ys) h
    have h' := reorder h (List.perm_middle.symm.cons b :
      (b::(c::xs++ys)).Perm (b::(xs++c::ys)))
    have cx := split b xs (c::ys) h'
    have small : dimS (reach b xs) = 0 := by
      apply Classical.byContradiction
      intro large
      apply no_cover b [c] xs ys _ h (by omega) (by omega) (by omega)
      simp
    obtain ⟨z,hz,control⟩ := ih _ h' small
    exact ⟨z,by simp [hz],control⟩

theorem controlled_pair (b c : Piece m) (xs : List (Piece m)) (h : Tight (b::c::xs))
    (control : dimS (reach b [c]) = 0) : PairFlat b c xs 0 := by
  have pos := (h.part b (by simp)).pos
  have t := split b [c] xs h
  have full : dimS (reach b xs) = b.d := by omega
  obtain ⟨_,⟨u,hu,rfl⟩,ne⟩ := dim_positive (reach_sub b xs) (by omega)
  have un : c.h u ≠ zero c.d := by
    intro e
    exact ne (narrow b [c] control u (by simp [vanish,e]))
  have rank := dim_of_nonzero (reach_sub c xs) ⟨u,hu,rfl⟩ un
  have other := split c [b] xs (reorder h (List.Perm.swap c b xs))
  have reverse : dimS (reach c [b]) = 0 := by omega
  have ib : faithful (b::xs) := by
    intro x hx
    apply h.inj
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hx _ (by simp)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact narrow _ _ reverse x (fun t ht => hx t (by simp at ht; simp [ht]))
    exact hx a (by simp [ha])
  have ic : faithful (c::xs) := by
    intro x hx
    apply h.inj
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact narrow _ _ control x (fun t ht => hx t (by simp at ht; simp [ht]))
    exact hx a ha
  have rb := rank_step b xs
  have rc := rank_step c xs
  rw [faithful_dim _ ib] at rb
  rw [faithful_dim _ ic] at rc
  exact ⟨by omega,by omega,ib,ic,pair_mixed _ _ _ h.aff⟩

theorem mate (b : Piece m) (xs : List (Piece m)) (h : Tight (b::xs)) :
    ∃ c rest, xs.Perm (c::rest) ∧ PairFlat b c rest 0 := by
  have p := h.part b (by simp)
  have full : dimS (reach b []) = b.d := by
    have e : reach b [] = all b.d := by
      funext u
      obtain ⟨x,rfl⟩ := p.onto u
      exact propext ⟨fun _ => trivial, fun _ => ⟨x,by simp [vanish],rfl⟩⟩
    rw [e,all_dim]
  have q := split b [] xs h
  have pos := p.pos
  have h' : Tight (b::(xs++[])) := by simpa using h
  obtain ⟨c,hc,ctrl⟩ := singleton_control b xs [] h' (by omega)
  obtain ⟨us,vs,rfl⟩ := List.mem_iff_append.mp hc
  exact ⟨c,us++vs,List.perm_middle,controlled_pair _ _ _
    (reorder h (List.perm_middle.cons b)) ctrl⟩

theorem unique_mate (a b c : Piece m) (xs : List (Piece m)) (h : Tight (a::b::c::xs))
    (ab : PairFlat a b (c::xs) 0) (ac : PairFlat a c (b::xs) 0) : False := by
  have pos := (h.part a (by simp)).pos
  have t := split a [b] (c::xs) h
  have rb := pair_rank ab
  have rc := pair_rank ac
  have z : dimS (reach a [b]) = 0 := by omega
  have mono := dim_subset (reach_sub a (b::xs)) (reach_sub a [b]) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,fun t ht => hx t (by simp at ht; simp [ht]),rfl⟩)
  omega

/-- Removing a matched pair keeps every other mate available. We
    retain the removed coordinates in the list of required zeros. -/
theorem remove_matched (a b : Piece m) (xs done : List (Piece m))
    (tight : Tight (a::b::(xs++done))) (h : Mates 0 (a::b::xs) done)
    (hab : PairFlat a b (xs++done) 0) : Mates 0 xs (a::b::done) := by
  intro c rs p
  have pp : (a::b::xs).Perm (c::a::b::rs) :=
    ((p.cons b).cons a).trans ((List.Perm.swap c b rs |>.cons a).trans
      (List.Perm.swap c a (b::rs)))
  obtain ⟨d,w,pw,hw'⟩ := h c _ pp
  have f := reorder tight (((p.append_right done).cons b).cons a)
  have h₁ := pair_perm (p.append_right done) hab
  have hd : d ∈ a::b::rs := pw.mem_iff.mpr (by simp)
  rcases List.mem_cons.mp hd with da|dbr
  · subst d
    have e' := pair_swap (pair_perm (pw.cons_inv.symm.append_right done) hw')
    exact False.elim (unique_mate a b c _ f h₁ e')
  rcases List.mem_cons.mp dbr with db|dr
  · subst d
    have wp := (List.Perm.swap a b rs).trans pw
    have e' := pair_swap (pair_perm (wp.cons_inv.symm.append_right done) hw')
    exact False.elim (unique_mate b a c _ (reorder f (List.Perm.swap b a _)) (pair_swap h₁) e')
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

theorem match_remaining (xs done : List (Piece m))
    (tight : Tight (xs++done)) (h : Mates 0 xs done) :
    ∃ pairs : List (Piece m × Piece m),
      xs.Perm (pairs.flatMap fun p => [p.1,p.2]) ∧
      ∀ p ∈ pairs, ∃ rest, (xs++done).Perm (p.1::p.2::rest) ∧ PairFlat p.1 p.2 rest 0 := by
  cases xs with
  | nil => exact ⟨[],.rfl,fun _ hu => (List.not_mem_nil hu).elim⟩
  | cons a xs =>
    obtain ⟨b,zs,p,hp⟩ := h a xs .rfl
    have pp : (a::xs).Perm (a::b::zs) := p.cons a
    have hp' := pp.append_right done
    have new := remove_matched a b zs done (reorder tight hp')
      (fun t rs u => h t rs (pp.trans u)) hp
    have pt : ((a::xs)++done).Perm (zs++a::b::done) := by
      apply hp'.trans
      exact (List.perm_middle.symm.cons a).trans List.perm_middle.symm
    obtain ⟨ps,perm,good⟩ := match_remaining zs (a::b::done) (reorder tight pt) new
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

/-- Exact pairing of arbitrary-width residual parts. Equality in the
    two flags and the coset obstruction replace any uniform derivative
    condition on independent triples. -/
theorem pairing (xs : List (Piece m)) (tight : Tight xs) : Matching 0 xs := by
  have h : Mates 0 xs [] := by
    intro a rs p
    obtain ⟨b,zs,q,matchAB⟩ := mate a rs (reorder tight p)
    exact ⟨b,zs,q,by simpa using matchAB⟩
  have ht : Tight (xs++[]) := by simpa using tight
  simpa only [List.append_nil,Matching] using match_remaining xs [] ht h

/-- Translations are absorbed in the two piece functions. Their
    equivalence is witnessed by an actual linear bijection. -/
def SameType (fixed : Bool) (b c : Piece m) : Prop :=
  ∃ M : Word b.d → Word c.d, Lin M ∧ (∀ u v, M u = M v → u = v) ∧
    (∀ v, ∃ u, M u = v) ∧
    (∀ x y z, mixed (fun t => b.f t ^^ c.f (M t)) x y z = false) ∧
    (fixed = true → ∀ x, (b.f x ^^ c.f (M x)) = (b.f (zero b.d) ^^ c.f (zero c.d)))

theorem rest_value (xs : List (Piece m)) {u : Word m} (h : vanish xs u) :
    board xs u = board xs (zero m) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [board,board,h b (by simp),b.lin.z,ih (fun a ha => h _ (by simp [ha]))]

theorem same_type {fixed : Bool} {bs : List (Piece m)}
    (out : fixed = true → ∀ x, board bs x = board bs (zero m))
    {b c : Piece m} {rest : List (Piece m)} (perm : bs.Perm (b::c::rest))
    (pair : PairFlat b c rest 0) : SameType fixed b c := by
  obtain ⟨_,sub,_,ib,ic,mix⟩ := pair_restrictions pair
  have full {a e : Piece m} (p : PairFlat a e rest 0) :
      dimS (reach a rest) = a.d := by
    have := pair_rank p
    have := (dimS_spec (reach_sub a rest)).1
    omega
  obtain ⟨U,hu⟩ := Classical.axiomOfChoice (lift_value b rest (full pair))
  have lin : Lin U := by
    constructor
    · exact ib _ _ (hu _).1 sub.z ((hu _).2.symm.trans b.lin.z.symm)
    · intro u v
      apply ib _ _ (hu _).1 (sub.add (hu u).1 (hu v).1)
      rw [b.lin.add,← (hu u).2,← (hu v).2,← (hu _).2]
  refine ⟨fun x => c.h (U x),Realize.compose lin c.lin,?_,?_,?_,?_⟩
  · intro u v eq
    exact (hu u).2.trans ((congrArg b.h (ic _ _ (hu u).1 (hu v).1 eq)).trans (hu v).2.symm)
  · intro v
    obtain ⟨x,hx,rfl⟩ := lift_value _ _ (full (pair_swap pair)) v
    exact ⟨b.h x,congrArg c.h (ib _ _ (hu _).1 hx (hu _).2.symm)⟩
  · have e : (fun x => b.f x ^^ c.f (c.h (U x))) = fun x => board [b,c] (U x) := by
      funext x
      simp only [board,Bool.xor_false,← (hu x).2]
    rw [e]
    intro x y z
    simpa only [mixed,deriv,lin.add] using mix _ _ (hu x).1 (hu y).1 (U z)
  · intro fix x
    have h := out fix (U x)
    rw [board_perm perm,board,board,board,board,rest_value rest (hu x).1,
      ← (hu x).2,b.lin.z,c.lin.z] at h
    have bit : ∀ a b c e z : Bool,
        (a ^^ (b ^^ z)) = (c ^^ (e ^^ z)) → (a ^^ b) = (c ^^ e) := by decide
    exact bit _ _ _ _ _ h

/-- A type-invariant labelling of the pieces gives precisely the
    pairing predicate used in the parity criterion. -/
theorem paired_types {β : Type} {fixed : Bool} {bs : List (Piece m)} (h : Tight bs)
    (out : fixed = true → ∀ x, board bs x = board bs (zero m))
    (label : Piece m → β)
    (invar : ∀ b ∈ bs, ∀ c ∈ bs, SameType fixed b c → label b = label c) :
    ResidualParity.Paired (bs.map label) := by
  classical
  apply (ResidualParity.pairing _).mpr
  apply EvenLabels.matching_labels bs (pairing bs h) label
  intro b c rest perm pair
  exact invar b (perm.mem_iff.mpr (by simp)) c (perm.mem_iff.mpr (by simp))
    (same_type out perm pair)

end Slice.Coset
