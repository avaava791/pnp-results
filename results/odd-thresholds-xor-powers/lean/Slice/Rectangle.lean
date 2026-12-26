import Std

/-!
A maximal translated flat satisfying the dot product equation and two
axis conditions is a product of a graph and its transposed graph.
All coordinates are finite binary words. A parameter dimension k encodes
an injective parametrization by k bits. The proof below counts orthogonal
vectors directly, with no rank or dimension claims as extra premises.
-/
namespace Slice.Rectangle
open scoped Classical
inductive Word : Nat → Type
  | nil : Word 0
  | cons {n : Nat} (b : Bool) (w : Word n) : Word (n+1)

variable {n : Nat}

def total : {m : Nat} → (Word m → Nat) → Nat
  | 0, f => f .nil
  | _+1, f => total (fun w => f (.cons false w)) + total (fun w => f (.cons true w))

theorem total_add (f g : Word n → Nat) :
    total (fun w => f w + g w) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem total_mono {f g : Word n → Nat} (h : ∀ w, f w ≤ g w) :
    total f ≤ total g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih (fun w => h (.cons false w))) (ih (fun w => h (.cons true w)))

theorem total_const (c : Nat) : total (fun _ : Word n => c) = 2^n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

def mark (p : Prop) [Decidable p] : Nat := if p then 1 else 0


variable {d : Nat}

theorem total_swap {m : Nat} (g : Word n → Word m → Nat) :
    total (fun x => total (g x)) = total (fun y => total (fun x => g x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih, total_add]

def zero : (s : Nat) → Word s
  | 0 => .nil
  | s+1 => .cons false (zero s)

theorem singleton (x : Word n) : total (fun y => mark (x = y)) = 1 := by
  induction x with
  | nil => simp [total, mark]
  | cons b x ih =>
    have hz : mark False = 0 := rfl
    cases b <;>
      simp only [total, Word.cons.injEq, Bool.true_eq_false, Bool.false_eq_true,
        true_and, false_and, hz, total_const, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
        ih]

def xorWord : {k : Nat} → Word k → Word k → Word k
  | 0, _, _ => .nil
  | _+1, .cons a x, .cons b y => .cons (a ^^ b) (xorWord x y)

theorem xor_zero (x y : Word d) : xorWord x y = zero d ↔ x = y := by
  induction x with
  | nil => cases y; simp [xorWord, zero]
  | cons a x ih =>
    cases y with
    | cons b y => cases a <;> cases b <;> simp [zero, xorWord, ih]

theorem shift_sum (w : Word d) (f : Word d → Nat) :
    total (fun v => f (xorWord v w)) = total f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [total, xorWord, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, ih (fun x => f (.cons true x)), ih (fun x => f (.cons false x))] <;>
      first | rfl | exact Nat.add_comm _ _

@[simp] theorem add0 (x : Word d) : xorWord x (zero d) = x := by
  induction x <;> simp_all [xorWord,zero]

theorem comm (x y : Word d) : xorWord x y = xorWord y x := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih => cases y; simp [xorWord,ih,Bool.xor_comm]

@[simp] theorem zeroAdd (x : Word d) : xorWord (zero d) x = x := by rw [comm,add0]

theorem assoc (x y z : Word d) :
    xorWord (xorWord x y) z = xorWord x (xorWord y z) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons b x ih => cases y; cases z; simp [xorWord,ih]

@[simp] theorem selfAdd (x : Word d) : xorWord x x = zero d := (xor_zero _ _).mpr rfl

@[simp] theorem cancel (x y : Word d) : xorWord (xorWord x y) y = x := by
  rw [assoc,selfAdd,add0]

theorem shuffle (x y z w : Word d) :
    xorWord (xorWord x y) (xorWord z w) = xorWord (xorWord x z) (xorWord y w) := by
  rw [assoc,← assoc y,comm y z,assoc,assoc]

def dot : {d : Nat} → Word d → Word d → Bool
  | 0, _, _ => false
  | _+1, .cons a x, .cons b y => (a && b) ^^ dot x y

@[simp] theorem dot_zero (w : Word n) : dot (zero n) w = false := by
  induction w <;> simp [dot,zero, *]

theorem dot_comm (w z : Word n) : dot w z = dot z w := by
  induction w with
  | nil => cases z; rfl
  | cons b w ih => cases z; simp [dot,ih,Bool.and_comm]

@[simp] theorem dot_zero_right (w : Word n) : dot w (zero n) = false := by
  rw [dot_comm,dot_zero]

theorem dot_add (x y z : Word n) : dot (xorWord x y) z = (dot x z ^^ dot y z) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      cases z with
      | cons c z =>
        simp only [xorWord,dot,ih]
        cases a <;> cases b <;> cases c <;> cases dot x z <;> cases dot y z <;> rfl

theorem dot_nonzero {z : Word n} (hz : z ≠ zero n) : ∃ w, dot w z = true := by
  induction z with
  | nil => exact False.elim (hz rfl)
  | @cons n a z ih =>
    cases a
    · obtain ⟨w,hw⟩ := ih (by simpa [zero] using hz)
      exact ⟨.cons false w,by simp [dot,hw]⟩
    · exact ⟨.cons true (zero n),by simp [dot]⟩

abbrev Pair (n : Nat) := Word n × Word n

def orig (n : Nat) : Pair n := (zero n,zero n)

def plus (a b : Pair n) : Pair n := (xorWord a.1 b.1,xorWord a.2 b.2)

local infixl:65 " ⊞ " => plus

@[simp] theorem plus_orig (a : Pair n) : a ⊞ orig n = a := by simp [plus,orig]
@[simp] theorem orig_plus (a : Pair n) : orig n ⊞ a = a := by simp [plus,orig]
@[simp] theorem double (a : Pair n) : a ⊞ a = orig n := by simp [plus,orig]

theorem plus_zero (a b : Pair n) : a ⊞ b = orig n ↔ a = b := by
  cases a; cases b; simp [plus,orig,xor_zero]

theorem plus_cancel (a b : Pair n) : a ⊞ b ⊞ b = a := by simp [plus,cancel]

theorem plus_comm (a b : Pair n) : a ⊞ b = b ⊞ a := by simp [plus,comm]

def ip (a b : Pair n) := dot a.1 b.1 ^^ dot a.2 b.2

@[simp] theorem ip_orig (w : Pair n) : ip (orig n) w = false := by simp [ip,orig]
@[simp] theorem ip_orig_right (w : Pair n) : ip w (orig n) = false := by simp [ip,orig]

theorem ip_add (a b c : Pair n) : ip (a ⊞ b) c = (ip a c ^^ ip b c) := by
  simp only [ip,plus,dot_add]
  cases dot a.1 c.1 <;> cases dot a.2 c.2 <;> cases dot b.1 c.1 <;> cases dot b.2 c.2 <;> rfl

theorem ip_add_left (a b c : Pair n) : ip a (b ⊞ c) = (ip a b ^^ ip a c) := by
  have h (x y : Pair n) : ip x y = ip y x := by simp [ip,dot_comm]
  rw [h,ip_add,h b a,h c a]

theorem ip_nonzero {c : Pair n} (hc : c ≠ orig n) : ∃ a, ip a c = true := by
  by_cases h : c.1 = zero n
  · have h' : c.2 ≠ zero n := fun hh => hc (Prod.ext h hh)
    obtain ⟨x,hx⟩ := dot_nonzero h'
    exact ⟨(zero n,x), by simp [ip,hx]⟩
  · obtain ⟨x,hx⟩ := dot_nonzero h
    exact ⟨(x,zero n), by simp [ip,hx]⟩

def sum (f : Pair n → Nat) := total fun a => total fun b => f (a,b)

theorem sum_add (f g : Pair n → Nat) : sum (fun z => f z + g z) = sum f + sum g := by
  simp only [sum,total_add]

theorem sum_mono {f g : Pair n → Nat} (h : ∀ z, f z ≤ g z) : sum f ≤ sum g := by
  unfold sum
  apply total_mono
  intro a
  exact total_mono (fun b => h (a,b))

theorem sum_const (n c : Nat) : sum (fun _ : Pair n => c) = 2^(n+n) * c := by
  simp only [sum,total_const,Nat.pow_add,Nat.mul_assoc]

theorem sum_shift (c : Pair n) (f : Pair n → Nat) : sum (fun z => f (z ⊞ c)) = sum f := by
  unfold sum
  conv => rhs; rw [← shift_sum c.1]
  apply congrArg total
  funext a
  exact shift_sum c.2 (fun b => f (xorWord a c.1,b))

theorem sum_swap {k : Nat} (g : Pair n → Word k → Nat) :
    sum (fun z => total (g z)) = total (fun t => sum (fun z => g z t)) := by
  unfold sum
  conv => lhs; arg 1; ext a; rw [total_swap (fun b => g (a,b))]
  exact total_swap (fun a t => total (fun b => g (a,b) t))

theorem sum_single (c : Pair n) : sum (fun z => mark (c = z)) = 1 := by
  have h (a : Word n) : total (fun b => mark (c = (a,b))) = mark (c.1 = a) := by
    by_cases e : c.1 = a
    · rw [← e]
      have hf : (fun b => mark (c = (c.1,b))) = fun b => mark (c.2 = b) := by
        funext b; cases c; simp
      rw [hf,singleton]; simp [mark]
    · have hn (b : Word n) : c ≠ (a,b) := fun eq => e (congrArg Prod.fst eq)
      simp [mark,hn,e,total_const]
  simp only [sum,h,singleton]

theorem sum_exact {f g : Pair n → Nat} (h : ∀ z, f z ≤ g z) (e : sum f = sum g) :
    ∀ z, f z = g z := by
  intro z
  by_cases eq : f z = g z
  · exact eq
  have h' : sum (fun t => f t + mark (z = t)) ≤ sum g := by
    apply sum_mono
    intro t
    have ht := h t
    by_cases hzt : z = t
    · subst t; simp [mark]; omega
    · simpa [mark,hzt] using ht
  rw [sum_add,sum_single] at h'
  omega

def weight (a b : Pair n) := if ip a b then 0 else 2

theorem orthogonal (b : Pair n) :
    sum (fun z => weight z b) = 2^(n+n) * (1 + mark (b = orig n)) := by
  by_cases eq : b = orig n
  · subst b; simp [weight,mark,sum_const]
  obtain ⟨c,hc⟩ := ip_nonzero eq
  have h : sum (fun z => weight z b + weight (z ⊞ c) b) = 2^(n+n) * 2 := by
    rw [← sum_const]
    apply congrArg sum
    funext z
    simp only [weight,ip_add,hc]
    cases ip z b <;> rfl
  rw [sum_add,sum_shift c (fun z => weight z b)] at h
  simp [mark,eq]; omega

variable {k : Nat}

/-- Directions z,w and independent offsets p,r describe a translated flat.
Injectivity is required of the combined parametrization alone. -/
structure Flat (k n : Nat) where
  z : Word k → Pair n
  w : Word k → Pair n
  p : Pair n
  r : Pair n
  zadd : ∀ a b, z (xorWord a b) = plus (z a) (z b)
  wadd : ∀ a b, w (xorWord a b) = plus (w a) (w b)
  faithful : ∀ a, z a = orig n → w a = orig n → a = zero k
  cone : ∀ a, ip (plus (z a) p) (plus (w a) r) = false

variable (P : Flat k n)

def zAt (a : Word k) := P.z a ⊞ P.p
def wAt (a : Word k) := P.w a ⊞ P.r

theorem z_zero : P.z (zero k) = orig n := by
  simpa using P.zadd (zero k) (zero k)

theorem w_zero : P.w (zero k) = orig n := by
  simpa using P.wadd (zero k) (zero k)

theorem z_shift (a b : Word k) : zAt P (xorWord a b) = zAt P a ⊞ P.z b := by
  unfold zAt
  rw [P.zadd]
  simp [plus,assoc,comm (P.z b).1 (P.p.1),comm (P.z b).2 (P.p.2)]

theorem w_shift (a b : Word k) : wAt P (xorWord a b) = wAt P a ⊞ P.w b := by
  unfold wAt
  rw [P.wadd]
  simp [plus,assoc,comm (P.w b).1 (P.r.1),comm (P.w b).2 (P.r.2)]

theorem fiber_orthogonal (a b : Word k) (h : P.z b = orig n) :
    ip (zAt P a) (P.w b) = false := by
  have hs : ip (zAt P (xorWord a b)) (wAt P (xorWord a b)) = false :=
    P.cone (xorWord a b)
  have hh : ip (zAt P a) (wAt P a) = false := P.cone a
  simpa [z_shift,w_shift,h,ip_add_left,hh] using hs

noncomputable def kernel (a : Word k) : Nat := mark (P.z a = orig n)
noncomputable def hits (b : Pair n) := total fun a => mark (zAt P a = b)
noncomputable def row (b : Pair n) :=
  total fun a => kernel P a * weight b (P.w a)

theorem kernel_pos : 1 ≤ total (kernel P) := by
  rw [← singleton (zero k)]
  apply total_mono
  intro a
  by_cases h : zero k = a
  · subst a; simp [kernel,mark,z_zero]
  · simp [mark,h]

theorem hit_eq (a : Word k) : hits P (zAt P a) = total (kernel P) := by
  unfold hits
  rw [← shift_sum a]
  apply congrArg total
  funext t
  rw [comm t a,z_shift]
  have he (u v : Pair n) : u ⊞ v = u ↔ v = orig n := by
    constructor
    · intro hv
      apply (plus_zero v (orig n)).mp
      have h1 := congrArg (fun z => z ⊞ u) hv
      simpa [plus_comm u v,plus_cancel] using h1
    · intro h; rw [h,plus_orig]
  simp only [kernel,he]

theorem miss_eq {b : Pair n} (h : ¬∃ a, zAt P a = b) : hits P b = 0 := by
  have hv (a : Word k) : zAt P a ≠ b := fun hs => h ⟨a,hs⟩
  simp [hits,mark,hv,total_const]

theorem row_pos {b : Pair n}
    (h : ∀ a, P.z a = orig n → ip b (P.w a) = false) :
    row P b = total (kernel P) + total (kernel P) := by
  unfold row
  rw [← total_add]
  apply congrArg total
  funext a
  by_cases he : P.z a = orig n
  · simp [weight,h a he,Nat.mul_two]
  · simp [kernel,mark,he]

theorem row_cancel {b : Pair n} (c : Word k) (hc : P.z c = orig n)
    (hv : ip b (P.w c) = true) : row P b = total (kernel P) := by
  let f := fun t => kernel P t * weight b (P.w t)
  have h : total (fun t => f t + f (xorWord t c)) =
      total (kernel P) + total (kernel P) := by
    rw [← total_add]
    apply congrArg total
    funext a
    simp only [f,kernel,P.zadd,hc,plus_orig,P.wadd,weight,ip_add_left,hv]
    cases ip b (P.w a) <;> simp [Nat.mul_two]
  rw [total_add,shift_sum] at h
  change total f = _
  omega

/-- Each orthogonal row pays for its kernel and its actual projection fiber. -/
theorem row_bound (b : Pair n) : total (kernel P) + hits P b ≤ row P b := by
  by_cases hh : ∃ a, zAt P a = b
  · obtain ⟨a,rfl⟩ := hh
    rw [hit_eq,row_pos P (fiber_orthogonal P a)]
    exact Nat.le_refl _
  rw [miss_eq P hh,Nat.add_zero]
  by_cases all : ∀ a, P.z a = orig n → ip b (P.w a) = false
  · rw [row_pos _ all]; omega
  obtain ⟨c,hc⟩ := Classical.not_forall.mp all
  have he : P.z c = orig n := Classical.byContradiction fun h => hc (fun h' => False.elim (h h'))
  have hn : ip b (P.w c) = true := by
    cases hv : ip b (P.w c)
    · exact False.elim (hc (fun _ => hv))
    · rfl
  rw [row_cancel P c he hn]
  exact Nat.le_refl _

theorem sum_hits : sum (hits P) = 2^k := by
  unfold hits
  rw [sum_swap (fun b a => mark (zAt P a = b))]
  simp only [sum_single,total_const,Nat.mul_one]

theorem total_mul (f : Word k → Nat) (s : Nat) :
    total (fun t => s * f t) = s * total f := by
  induction k with
  | zero => rfl
  | succ a ih => simp only [total,ih,Nat.mul_add]

theorem sum_rows : sum (row P) = 2^(n+n) * (total (kernel P) + 1) := by
  unfold row
  rw [sum_swap (fun b a => kernel P a * weight b (P.w a))]
  conv => rhs; rw [← singleton (zero k),← total_add,← total_mul]
  apply congrArg total
  funext a
  by_cases h : P.z a = orig n
  · have hz (b : Pair n) : kernel P a * weight b (P.w a) = weight b (P.w a) := by
      simp [kernel,mark,h]
    simp only [hz,orthogonal]
    have hw : P.w a = orig n ↔ zero k = a := by
      constructor
      · intro h'; exact (P.faithful a h h').symm
      · intro h'; subst a; exact w_zero P
    simp only [hw,kernel,h]
    simp [mark]
  · have hn : zero k ≠ a := fun e => h (e ▸ z_zero P)
    simp [kernel,mark,h,hn,sum_const]

include P in
theorem size_bound : 2^k ≤ 2^(n+n) := by
  have h := sum_mono (row_bound P)
  rw [sum_add,sum_const,sum_hits,sum_rows,Nat.mul_add,Nat.mul_one] at h
  omega

theorem saturation (hk : k = n+n) (b : Pair n) :
    total (kernel P) + hits P b = row P b := by
  apply sum_exact (row_bound P) _ b
  rw [sum_add,sum_const,sum_hits,sum_rows,Nat.mul_add,Nat.mul_one,congrArg (fun k => 2^k) hk]

theorem zero_hit (hk : k = n+n) : ∃ t, zAt P t = orig n := by
  apply Classical.byContradiction
  intro h
  have eq := saturation P hk (orig n)
  rw [row_pos P (fun a _ => ip_orig (P.w a)),miss_eq P h] at eq
  have := kernel_pos P
  omega

include P in
theorem dimension_bound : k ≤ n+n :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (size_bound P)

/-- The input coordinates are grouped as z=(u,v), w=(t,s).
The implications apply only to points lying in the given flat. -/
structure Axes (P : Flat k n) : Prop where
  at_u : ∀ a, (zAt P a).1 = zero n → (wAt P a).2 = zero n
  at_v : ∀ a, (zAt P a).2 = zero n → (wAt P a).1 = zero n

theorem axes_at_zero (ha : Axes P) {a : Word k} (hz : zAt P a = orig n) :
    wAt P a = orig n :=
  Prod.ext (ha.at_v a (by rw [hz]; rfl)) (ha.at_u a (by rw [hz]; rfl))

theorem kernel_trivial (hk : k = n+n) (ha : Axes P) (t : Word k) (ht : P.z t = orig n) :
    t = zero k := by
  obtain ⟨a,hz⟩ := zero_hit P hk
  have hw := axes_at_zero P ha hz
  have ht' : zAt P (xorWord a t) = orig n := by rw [z_shift,hz,ht,orig_plus]
  have hwt := axes_at_zero P ha ht'
  rw [w_shift,hw,orig_plus] at hwt
  exact P.faithful t ht hwt

theorem z_injective (hk : k = n+n) (ha : Axes P) {a b : Word k} (h : P.z a = P.z b) :
    a = b :=
  (xor_zero a b).mp (kernel_trivial P hk ha (xorWord a b) (by rw [P.zadd,h,double]))

theorem z_onto (hk : k = n+n) (ha : Axes P) (b : Pair n) : ∃ t, zAt P t = b := by
  apply Classical.byContradiction
  intro h
  have eq := saturation P hk b
  have hep (a : Word k) (hx : P.z a = orig n) : ip b (P.w a) = false := by
    rw [kernel_trivial P hk ha a hx,w_zero,ip_orig_right]
  rw [row_pos P hep,miss_eq P h] at eq
  have := kernel_pos P
  omega

theorem linear_onto (hk : k = n+n) (ha : Axes P) (b : Pair n) : ∃ t, P.z t = b := by
  obtain ⟨t,ht⟩ := z_onto P hk ha (b ⊞ P.p)
  unfold zAt at ht
  exact ⟨t,by simpa [plus_cancel] using congrArg (fun y => y ⊞ P.p) ht⟩

def member (z w : Pair n) := ∃ a, zAt P a = z ∧ wAt P a = w

theorem recenter (hk : k = n+n) (ha : Axes P) (z w : Pair n) :
    member P z w ↔ ∃ t, P.z t = z ∧ P.w t = w := by
  obtain ⟨a,hz⟩ := zero_hit P hk
  have hw := axes_at_zero P ha hz
  constructor
  · rintro ⟨b,rfl,rfl⟩
    have hp := (plus_zero _ _).mp hz
    have hr := (plus_zero _ _).mp hw
    exact ⟨xorWord b a, by rw [P.zadd,hp]; rfl, by rw [P.wadd,hr]; rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    exact ⟨xorWord a b, by rw [z_shift,hz,orig_plus], by rw [w_shift,hw,orig_plus]⟩

theorem graph_form (hk : k = n+n) (ha : Axes P) :
    ∃ g : Pair n → Pair n, (∀ z z', g (z ⊞ z') = g z ⊞ g z') ∧
    ∀ z w, member P z w ↔ w = g z := by
  let a (z : Pair n) := Classical.choose (linear_onto P hk ha z)
  have h (z) : P.z (a z) = z := Classical.choose_spec (linear_onto P hk ha z)
  let g (z : Pair n) := P.w (a z)
  refine ⟨g,?_,?_⟩
  · intro z z'
    have he : a (z ⊞ z') = xorWord (a z) (a z') := by
      apply z_injective P hk ha
      rw [h,P.zadd,h,h]
    exact (congrArg P.w he).trans (P.wadd _ _)
  · intro z w
    rw [recenter P hk ha]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact congrArg P.w (z_injective P hk ha (hb.trans (h z).symm))
    · rintro rfl
      exact ⟨a z,h z,rfl⟩

def linear (M : Word n → Word n) : Prop :=
  ∀ u v, M (xorWord u v) = xorWord (M u) (M v)

def transposes (M T : Word n → Word n) : Prop :=
  ∀ u v, dot (M u) v = dot u (T v)

def rectangleOf (M T : Word n → Word n) : Prop :=
  ∀ u s t v, member P (u,v) (t,s) ↔ s = M u ∧ t = T v

/-- No promise that the flat is already linear, split, or surjective on the
two input words is needed. The conclusion gives *all* points of a rectangle. -/
theorem maximal_rectangle (hk : k = n+n) (ha : Axes P) :
    ∃ M T : Word n → Word n, linear M ∧ linear T ∧ transposes M T ∧ rectangleOf P M T := by
  obtain ⟨g,hadd,hmem⟩ := graph_form P hk ha
  let M (u : Word n) := (g (u,zero n)).2
  let T (v : Word n) := (g (zero n,v)).1
  have hgm (u : Word n) : (g (u,zero n)).1 = zero n := by
    obtain ⟨a,ha',hb'⟩ := (hmem (u,zero n) _).mpr rfl
    rw [← hb']
    exact ha.at_v a (by rw [ha'])
  have hgt (v : Word n) : (g (zero n,v)).2 = zero n := by
    obtain ⟨a,ha',hb'⟩ := (hmem (zero n,v) _).mpr rfl
    rw [← hb']
    exact ha.at_u a (by rw [ha'])
  have hg (u v : Word n) : g (u,v) = (T v,M u) := by
    have h := hadd (u,zero n) (zero n,v)
    simpa [plus,hgm,hgt,T,M] using h
  refine ⟨M,T,?_,?_,?_,?_⟩
  · intro u v
    have h := congrArg Prod.snd (hadd (u,zero n) (v,zero n))
    simpa [M,plus] using h
  · intro u v
    have h := congrArg Prod.fst (hadd (zero n,u) (zero n,v))
    simpa [T,plus] using h
  · intro u v
    obtain ⟨a,hz,hw⟩ := (hmem (u,v) (T v,M u)).mpr (hg u v).symm
    have h : ip (zAt P a) (wAt P a) = false := P.cone a
    rw [hz,hw] at h
    change (dot u (T v) ^^ dot v (M u)) = false at h
    rw [dot_comm v (M u)] at h
    cases h1 : dot (M u) v <;> cases h2 : dot u (T v) <;> simp [h1,h2] at h <;> rfl
  · intro u s t v
    rw [hmem,hg,Prod.mk.injEq,and_comm]

theorem unique_matrix {M T M' T' : Word n → Word n}
    (h : rectangleOf P M T) (h' : rectangleOf P M' T') : M = M' ∧ T = T' := by
  have e (u v : Word n) := (h' u (M u) (T v) v).mp ((h _ _ _ _).mpr ⟨rfl,rfl⟩)
  exact ⟨funext (fun u => (e u (zero n)).1), funext (fun v => (e (zero n) v).2)⟩

/-- An implication evaluated at every point of the maximal rectangle
tests the prescribed matrix entry. The column and row are the input
vectors for the matrix and the output dot product, respectively. -/
theorem entry_test {M T : Word n → Word n} (h : rectangleOf P M T)
    (col row : Word n) (bit : Bool) :
    (∀ a, (zAt P a).1 = col → dot row (wAt P a).2 = bit) ↔ dot row (M col) = bit := by
  constructor
  · intro he
    obtain ⟨a,hz,hw⟩ := (h col (M col) (T (zero n)) (zero n)).mpr ⟨rfl,rfl⟩
    have := he a (by rw [hz])
    rw [hw] at this
    exact this
  · intro he a hz
    have hm := (h (zAt P a).1 (wAt P a).2 (wAt P a).1 (zAt P a).2).mp ⟨a,rfl,rfl⟩
    rw [hm.1,hz]
    exact he

end Slice.Rectangle
