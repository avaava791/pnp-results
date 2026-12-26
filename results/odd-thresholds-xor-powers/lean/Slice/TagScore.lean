import Slice.Rigid

/-!
Local dimension scores for the tagged two-endpoint construction.

The parameter space Word m represents an m-dimensional affine flat.
Translations are absorbed into the endpoint functions.  The two projections
may mix all m parameters.  A one-tag certificate supplies geometric caps and
the local table tests, never a conclusion about the score or about pairing.
For two tags it suffices to supply the lower-cap certificate on one slice.
-/

namespace Slice.TagScore
open Slice.Block
open scoped Classical

variable {m n h k q : Nat}

/-- Directions of constant first difference on the parameter space. -/
def fixedDiff (f : Word m → Bool) (u : Word m) : Prop :=
  ∀ x, deriv f u x = deriv f u (zero m)

theorem fixed_sub (f : Word m → Bool) : Sub (fixedDiff f) := by
  constructor
  · intro x; simp [deriv]
  · intro u v hu hv x
    have add (z : Word m) : deriv f (xorWord u v) z =
        (deriv f v (xorWord z u) ^^ deriv f u z) := by
      simp [deriv,assoc]
    rw [add,add,hv,hu,hv (xorWord (zero m) u)]

noncomputable def score (f : Word m → Bool) := m + dimS (fixedDiff f)
noncomputable def endpoint (a : Piece m) := dimS (reach a [])
noncomputable def kernel (a b : Piece m) := dimS (vanish [a,b])
noncomputable def joint (a b : Piece m) := m - kernel a b

theorem kernel_comm (a b : Piece m) : kernel a b = kernel b a := by
  unfold kernel
  have eq : vanish [a,b] = vanish [b,a] := by
    funext u
    simp [vanish,and_comm]
  rw [eq]

theorem joint_balance (a b : Piece m) :
    kernel a b + joint a b = m := by
  unfold joint
  have ha : kernel a b ≤ m := (dimS_spec (vanish_sub [a,b])).1
  omega

theorem reach_mono (a : Piece m) (xs : List (Piece m)) :
    ∀ u, reach a xs u → reach a [] u := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,fun t ht => (List.not_mem_nil ht).elim,rfl⟩

theorem endpoint_balance (a : Piece m) :
    dimS (vanish [a]) + endpoint a = m := by
  have h0 : dimS (vanish ([] : List (Piece m))) = m := by
    have h : vanish ([] : List (Piece m)) = fun _ => True := by
      funext u; simp [vanish]
    rw [h]
    simp [dimS,sizeOfSet,mark,total_const,Nat.log2_two_pow]
  exact (rank_step a []).trans h0

theorem joint_balance_left (a b : Piece m) :
    dimS (reach a [b]) + endpoint b = joint a b := by
  have e : kernel a b + dimS (reach a [b]) = dimS (vanish [b]) := rank_step a [b]
  have := joint_balance a b
  have := endpoint_balance b
  omega

theorem joint_le (a b : Piece m) :
    joint a b ≤ endpoint a + endpoint b := by
  have h : dimS (reach a [b]) ≤ endpoint a :=
    dim_subset (reach_sub _ _) (reach_sub _ _) (reach_mono _ _)
  rw [← joint_balance_left a b]
  omega

theorem same_space {P Q : Word m → Prop} (hp : Sub P) (hq : Sub Q)
    (incl : ∀ x, P x → Q x) (he : dimS P = dimS Q) :
    ∀ x, Q x → P x := by
  intro x hx
  apply Classical.byContradiction
  intro no
  have h : sizeOfSet P + 1 ≤ sizeOfSet Q := by
    rw [← singleton x]
    unfold sizeOfSet
    rw [← total_add]
    apply total_mono
    intro v
    by_cases h1 : x = v
    · subst v; simp [mark,no,hx]
    by_cases hv : P v
    · simp [mark,h1,hv,incl v hv]
    simp [mark,h1,hv]
  rw [(dimS_spec hp).2,(dimS_spec hq).2,he] at h
  omega

/-- Equality in the rank bound gives the full product, with no assumption
    of coordinate independence on the original parametrization. -/
theorem joint_product (a b : Piece m) (he : joint a b = endpoint a + endpoint b) :
    ∀ x y, reach a [] x → reach b [] y → ∃ z, a.h z = x ∧ b.h z = y := by
  have ha : dimS (reach a [b]) = dimS (reach a []) := by
    change dimS (reach a [b]) = endpoint a
    have := joint_balance_left a b
    omega
  intro x y hx hy
  obtain ⟨w,_,rfl⟩ := hy
  have hz : reach a [] (a.h w) := ⟨w,fun t ht => (List.not_mem_nil ht).elim,rfl⟩
  obtain ⟨u,hu,e⟩ := same_space (reach_sub a [b]) (reach_sub a [])
    (reach_mono _ _) ha _ ((reach_sub _ _).add hx hz)
  refine ⟨xorWord u w,?_,?_⟩
  · rw [a.lin.add,← e,cancel]
  · rw [b.lin.add,hu b (by simp),zeroAdd]

/-- The four-term test used for high-rank endpoints, specialized to two
    translates on each of two distinct labels and a constant correction. -/
def noCollision (h : Nat) (a b : Piece m) : Prop :=
  h ≤ endpoint a → h ≤ endpoint b →
  ∀ u v c, (∀ x,
    (a.f (xorWord (a.h x) u) ^^ b.f (xorWord (b.h x) v)) =
      (a.f (a.h x) ^^ b.f (b.h x) ^^ c)) →
    u = zero a.d ∧ v = zero b.d

theorem high_kernel (a b : Piece m) (ha : h ≤ endpoint a) (hb : h ≤ endpoint b)
    (hc : noCollision h a b) :
    fixedDiff (board [a,b]) = vanish [a,b] := by
  funext u
  apply propext
  constructor
  · intro hu
    have eq := hc ha hb (a.h u) (b.h u) (deriv (board [a,b]) u (zero m)) (by
      intro x
      have hh := hu x
      unfold deriv at hh
      have bit : ∀ r s t : Bool, (r ^^ s) = t → r = (s ^^ t) := by decide
      simpa [deriv,board,a.lin.add,b.lin.add] using bit _ _ _ hh)
    simpa [vanish] using eq
  · intro hu x
    simp [deriv,board,a.lin.z,b.lin.z,a.lin.add,b.lin.add,hu a (by simp),hu b (by simp)]

/-- If the low-rank endpoint is fixed, the high-rank endpoint cannot
    move in a direction of constant first difference. -/
theorem low_vanish (a b : Piece m) (hh : 2 ≤ h)
    (hb : h ≤ endpoint b) (hs : StrongAt (h-1) b)
    (u : Word m) (hu : fixedDiff (board [a,b]) u) (hz : a.h u = zero a.d) :
    b.h u = zero b.d := by
  unfold endpoint at hb
  rcases hs with small|sep
  · omega
  apply Classical.byContradiction
  intro no
  have bound : dimS (reach b []) ≤ 1 := by
    apply dim_line (reach_sub _ _) (b.h u)
    intro w hw
    by_cases zeroW : w = zero b.d
    · exact .inl zeroW
    right
    apply Classical.byContradiction
    intro diff
    have wu : reach b [] (b.h u) := ⟨u,fun t ht => (List.not_mem_nil ht).elim,rfl⟩
    obtain ⟨x,hx⟩ := sep _ _ wu hw no zeroW (Ne.symm diff)
    obtain ⟨v,_,rfl⟩ := hw
    have e : mixed (board [a,b]) u v x = false := by
      unfold mixed deriv
      have h1 := hu (xorWord x v)
      have h2 := hu x
      unfold deriv at h1 h2
      rw [h1,h2]
      simp
    rw [show [a,b] = [a]++[b] from rfl,mixed_append,mixed_project,mixed_project,hx] at e
    simp [mixed,deriv,hz] at e
  omega

theorem inter_dim {P Q : Word m → Prop} (hp : Sub P) (hq : Sub Q) :
    dimS P + dimS Q ≤ m + dimS (fun x => P x ∧ Q x) := by
  have hh : Sub (fun x => P x ∧ Q x) :=
    ⟨⟨hp.z,hq.z⟩,fun hx hy => ⟨hp.add hx.1 hy.1,hq.add hx.2 hy.2⟩⟩
  have hn := inter_count hp hq
  rw [(dimS_spec hp).2,(dimS_spec hq).2,(dimS_spec hh).2,← Nat.pow_add,
    ← Nat.pow_add] at hn
  exact Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge hn (Nat.pow_lt_pow_right (by decide) lt)

theorem low_kernel (a b : Piece m) (hh : 2 ≤ h)
    (hb : h ≤ endpoint b) (hs : StrongAt (h-1) b) :
    dimS (fixedDiff (board [a,b])) ≤ kernel a b + endpoint a := by
  have hp := fixed_sub (board [a,b])
  have hq := vanish_sub [a]
  have hi := inter_dim hp hq
  have hs' : Sub (fun x => fixedDiff (board [a,b]) x ∧ vanish [a] x) :=
    ⟨⟨hp.z,hq.z⟩,fun hx hy => ⟨hp.add hx.1 hy.1,hq.add hx.2 hy.2⟩⟩
  have he : dimS (fun x => fixedDiff (board [a,b]) x ∧ vanish [a] x) ≤ kernel a b := by
    apply dim_subset hs' (vanish_sub [a,b])
    intro u hu
    have ha := hu.2 a (by simp)
    have hb' := low_vanish a b hh hb hs u hu.1 ha
    simp [vanish,ha,hb']
  have := endpoint_balance a
  omega

theorem board_swap (a b : Piece m) : board [a,b] = board [b,a] := by
  funext u; simp [board,Bool.xor_comm]

/-- Abstract input to the single-tag calculation. The geometry bounds the
    joint rank by 2q and the common kernel by k. At maximum joint rank,
    the two axis guards separately bound each endpoint rank by q.
    Endpoint functions are evaluated at a.d, b.d bits respectively. -/
structure Edge (h k q : Nat) (a b : Piece m) : Prop where
  kernel_cap : kernel a b ≤ k
  joint_cap : joint a b ≤ 2*q
  axes : joint a b = 2*q → endpoint a ≤ q ∧ endpoint b ≤ q
  width_left : a.d + 2*h ≤ 2*q
  width_right : b.d + 2*h ≤ 2*q
  strong_left : StrongAt (h-1) a
  strong_right : StrongAt (h-1) b
  compare : noCollision h a b

structure Saturated (k q : Nat) (a b : Piece m) : Prop where
  flat_dim : m = k + 2*q
  kernel_max : kernel a b = k
  rank_left : endpoint a = q
  rank_right : endpoint b = q
  directions : fixedDiff (board [a,b]) = vanish [a,b]
  zero_slope : ∀ u, fixedDiff (board [a,b]) u → ∀ x, deriv (board [a,b]) u x = false
  product : ∀ x y, reach a [] x → reach b [] y → ∃ z, a.h z = x ∧ b.h z = y

theorem low_score (a b : Piece m) (hh : 2 ≤ h)
    (ha : endpoint a < h) (hb : h ≤ endpoint b)
    (hs : StrongAt (h-1) b) (hw : b.d + 2*h ≤ 2*q)
    (hk : kernel a b ≤ k) :
    score (board [a,b]) < 2*k + 2*q := by
  have hδ := low_kernel a b hh hb hs
  have hr : endpoint b ≤ b.d := (dimS_spec (reach_sub _ _)).1
  have := joint_le a b
  have := joint_balance a b
  unfold score
  omega

theorem high_score (a b : Piece m) (he : Edge h k q a b)
    (ha : h ≤ endpoint a) (hb : h ≤ endpoint b) :
    score (board [a,b]) ≤ 2*k + 2*q ∧
    (score (board [a,b]) = 2*k + 2*q → Saturated k q a b) := by
  have dir := high_kernel a b ha hb he.compare
  have hs : score (board [a,b]) = m + kernel a b := by
    unfold score kernel; rw [dir]
  have hK := he.kernel_cap
  have hJ := he.joint_cap
  have := joint_balance a b
  refine ⟨by omega,?_⟩
  intro eq
  have hj : joint a b = 2*q := by omega
  obtain ⟨h1,h2⟩ := he.axes hj
  have := joint_le a b
  refine ⟨by omega,by omega,by omega,by omega,dir,?_,joint_product a b (by omega)⟩
  intro u hu x
  rw [dir] at hu
  simp [deriv,board,a.lin.add,b.lin.add,hu a (by simp),hu b (by simp)]

theorem one_tag (a b : Piece m) (hh : 2 ≤ h) (hq : 2*h ≤ q)
    (he : Edge h k q a b) :
    score (board [a,b]) ≤ 2*k + 2*q ∧
    (score (board [a,b]) = 2*k + 2*q → Saturated k q a b) := by
  by_cases ha : h ≤ endpoint a
  · by_cases hb : h ≤ endpoint b
    · exact high_score a b he ha hb
    · have hk : kernel b a ≤ k := by rw [kernel_comm b a]; exact he.kernel_cap
      have lt := low_score b a hh (by omega) ha he.strong_left he.width_left hk
      rw [board_swap b a] at lt
      exact ⟨Nat.le_of_lt lt, fun e => (Nat.ne_of_lt lt e).elim⟩
  by_cases hb : h ≤ endpoint b
  · have lt := low_score a b hh (by omega) hb he.strong_right he.width_right he.kernel_cap
    exact ⟨Nat.le_of_lt lt, fun e => (Nat.ne_of_lt lt e).elim⟩
  have lt : score (board [a,b]) < 2*k + 2*q := by
    have := joint_le a b
    have := joint_balance a b
    have := he.kernel_cap
    have := (dimS_spec (fixed_sub (board [a,b]))).1
    unfold score
    omega
  exact ⟨Nat.le_of_lt lt, fun e => (Nat.ne_of_lt lt e).elim⟩

/-- Pulling back along a linear parametrization of a slice loses at most
    m-n dimensions of constant differences. No independence of the kernel
    and the slice is assumed. -/
theorem slice_rank (f : Word m → Bool) (p : Word n → Word m) (hp : Lin p) :
    dimS (fixedDiff f) + n ≤ m + dimS (fixedDiff (fun x => f (p x))) := by
  let D := fixedDiff f
  have hd : Sub D := fixed_sub _
  have h1 := sub_pre hd hp
  have h2 := sub_grow hd hp
  have e := grow_count hd hp
  change sizeOfSet (grow D p) * sizeOfSet (fun x => D (p x)) = sizeOfSet D * 2^n at e
  rw [(dimS_spec h2).2,(dimS_spec h1).2,(dimS_spec hd).2,← Nat.pow_add,← Nat.pow_add] at e
  have e' := congrArg Nat.log2 e
  simp only [Nat.log2_two_pow] at e'
  have hl := (dimS_spec h2).1
  have hr := dim_subset h1 (fixed_sub (fun x => f (p x))) (by
    intro u hu x
    change fixedDiff f (p u) at hu
    simpa [deriv,hp.add,hp.z] using hu (p x))
  unfold D at *
  omega

/-- A two-tag flat can be sliced by one parity, leaving a one-tag
    parametrization whose free kernel cap drops from 2q to k. -/
theorem two_tags (f : Word m → Bool) (p : Word n → Word m) (hp : Lin p)
    (hm : m = n+1) (a b : Piece n)
    (slice : (fun x => f (p x)) = board [a,b])
    (hh : 2 ≤ h) (hq : 2*h ≤ q) (hk : k+2 ≤ 2*q)
    (he : Edge h k q a b) :
    score f < 6*q := by
  have his := slice_rank f p hp
  rw [slice] at his
  have hlo := (one_tag a b hh hq he).1
  unfold score at *
  omega

/-- Exterior case. Above the half-width cutoff the random-table test is
    needed only for nonzero directions of constant first difference. -/
theorem exterior (f : Word m → Bool) (hm : m ≤ 6*q)
    (test : 3*q ≤ m → ∀ u, fixedDiff f u → u = zero m) :
    score f ≤ 6*q ∧ (score f = 6*q → m = 6*q ∧ dimS (fixedDiff f) = 0) := by
  by_cases large : 3*q ≤ m
  · have hn : dimS (fixedDiff f) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨x,hx,ne⟩ := dim_positive (fixed_sub f) pos
      exact ne (test large _ hx)
    unfold score
    omega
  have := (dimS_spec (fixed_sub f)).1
  unfold score
  omega

/-- The three alternatives supplied by the ambient geometric and
    table arguments. The tag split has codimension one. The offset for
    that slice is chosen as the origin of the original parametrization. -/
inductive Local (h q : Nat) (f : Word m → Bool) : Prop
  | outside (hm : m ≤ 6*q)
      (test : 3*q ≤ m → ∀ u, fixedDiff f u → u = zero m)
  | single (a b : Piece m) (hg : f = board [a,b]) (he : Edge h (2*q) q a b)
  | double (n k : Nat) (p : Word n → Word m) (hp : Lin p) (hm : m = n+1)
      (a b : Piece n) (slice : (fun x => f (p x)) = board [a,b])
      (hk : k+2 ≤ 2*q) (he : Edge h k q a b)

/-- Complete conditional local classification. The second alternative
    supplies full independent endpoint variation and zero kernel slopes. -/
theorem classify (f : Word m → Bool) (hh : 2 ≤ h) (hq : 2*h ≤ q)
    (ht : Local h q f) :
    score f ≤ 6*q ∧ (score f = 6*q →
      (m = 6*q ∧ dimS (fixedDiff f) = 0) ∨
      (∃ a b : Piece m, f = board [a,b] ∧ Saturated (2*q) q a b)) := by
  cases ht with
  | outside hm test =>
    have hout := exterior f hm test
    exact ⟨hout.1, fun eq => .inl (hout.2 eq)⟩
  | single a b hg he =>
    subst f
    have hone := one_tag a b hh hq he
    rw [show 2*(2*q)+2*q = 6*q by omega] at hone
    exact ⟨hone.1, fun eq => .inr ⟨a,b,rfl,hone.2 eq⟩⟩
  | double _ _ p hp hm a b hs hk he =>
    have hlt := two_tags f p hp hm a b hs hh hq hk he
    exact ⟨Nat.le_of_lt hlt, fun eq => (Nat.ne_of_lt hlt eq).elim⟩

end Slice.TagScore
