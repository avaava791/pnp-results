import Slice.Optimum

namespace Slice.Block
open scoped Classical
variable {m d : Nat}

noncomputable def dimS (P : Word d → Prop) := (sizeOfSet P).log2

theorem dimS_spec {P : Word d → Prop} (hp : Sub P) :
    dimS P ≤ d ∧ sizeOfSet P = 2^dimS P := by
  obtain ⟨i,hi,he⟩ := sub_size hp
  unfold dimS
  rw [he,Nat.log2_two_pow]
  exact ⟨hi,rfl⟩

/-- A block of a linearly parameterized flat. Its affine offset is
    absorbed into f, so each block may have its own translation. -/
structure Piece (m : Nat) where
  d : Nat
  units : Nat
  h : Word m → Word d
  f : Word d → Bool
  lin : Lin h

def vanish (bs : List (Piece m)) (x : Word m) := ∀ b ∈ bs, b.h x = zero b.d

def reach (b : Piece m) (xs : List (Piece m)) (y : Word b.d) :=
  ∃ x, vanish xs x ∧ y = b.h x

def board : List (Piece m) → Word m → Bool
  | [], _ => false
  | b :: bs, x => b.f (b.h x) ^^ board bs x

def deriv (f : Word m → Bool) (u x : Word m) := f (xorWord x u) ^^ f x

def mixed (f : Word m → Bool) (u v : Word m) := deriv (deriv f u) v

def flatOutput (bs : List (Piece m)) :=
  ∀ u v x, mixed (board bs) u v x = false

theorem vanish_sub (bs : List (Piece m)) : Sub (vanish bs) := by
  constructor
  · exact fun b _ => b.lin.z
  · intro x y hx hy b hb
    rw [b.lin.add,hx b hb,hy b hb,selfAdd]

theorem reach_sub (b : Piece m) (xs : List (Piece m)) : Sub (reach b xs) := by
  constructor
  · exact ⟨_,(vanish_sub xs).z,b.lin.z.symm⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(vanish_sub xs).add hx hy,(b.lin.add x y).symm⟩

theorem rank_step (b : Piece m) (xs : List (Piece m)) :
    dimS (vanish (b::xs)) + dimS (reach b xs) = dimS (vanish xs) := by
  let Z := fun y => zero b.d = y
  have hz : Sub Z := ⟨rfl,by rintro _ _ rfl rfl; exact (selfAdd _).symm⟩
  have hm := restricted_grow_count (vanish_sub xs) hz b.lin
  have hZ : sizeOfSet Z = 1 := singleton _
  have flip (w : Word b.d) : Z w ↔ w = zero b.d := eq_comm
  have h1 : (fun y => ∃ x, vanish xs x ∧ Z (xorWord y (b.h x))) = reach b xs := by
    funext y
    simp only [flip,xor_zero,reach]
  have h2 : (fun x => vanish xs x ∧ Z (b.h x)) = vanish (b::xs) := by
    funext x
    simp [flip,vanish,and_comm]
  rw [h1,h2,hZ,Nat.one_mul,(dimS_spec (reach_sub b xs)).2,
    (dimS_spec (vanish_sub (b::xs))).2,(dimS_spec (vanish_sub xs)).2,
    Nat.mul_comm,← Nat.pow_add] at hm
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 hm

theorem mixed_append (xs ys : List (Piece m)) (u v x : Word m) :
    mixed (board (xs++ys)) u v x = (mixed (board xs) u v x ^^ mixed (board ys) u v x) := by
  have join (z : Word m) : board (xs++ys) z = (board xs z ^^ board ys z) := by
    induction xs with
    | nil => simp [board]
    | cons b bs ih => simp [board,ih]
  simp only [mixed,deriv,join]
  have bit : ∀ a b c d e f g h : Bool, (((a ^^ b) ^^ (c ^^ d)) ^^ ((e ^^ f) ^^ (g ^^ h))) =
    (((a ^^ c) ^^ (e ^^ g)) ^^ ((b ^^ d) ^^ (f ^^ h))) := by decide
  exact bit _ _ _ _ _ _ _ _

theorem mixed_project (b : Piece m) (u v x : Word m) :
    mixed (board [b]) u v x = mixed b.f (b.h u) (b.h v) (b.h x) := by
  simp [mixed,deriv,board,b.lin.add]

theorem mixed_vanish (xs : List (Piece m)) {u v : Word m}
    (h : vanish xs u ∨ vanish xs v) (x : Word m) : mixed (board xs) u v x = false := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have h' : vanish bs u ∨ vanish bs v := h.imp
      (fun hu a ha => hu a (by simp [ha])) (fun hv a ha => hv a (by simp [ha]))
    rw [show b::bs=[b]++bs from rfl,mixed_append,ih h',mixed_project]
    rcases h with h|h
    · simp [mixed,deriv,h b (by simp)]
    · simp [mixed,deriv,h b (by simp)]

/-- The base point ranges over the entire projection, even when the two
    compensating directions together do not span that projection. -/
theorem mixed_on_projection (xs ys : List (Piece m)) (b : Piece m)
    (hf : flatOutput (xs++b::ys)) {u v : Word b.d}
    (hu : reach b xs u) (hv : reach b ys v) (x : Word m) :
    mixed b.f u v (b.h x) = false := by
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  have h := hf p q x
  rw [show b::ys=[b]++ys from rfl,mixed_append,mixed_append,
    mixed_vanish xs (Or.inl hp),mixed_vanish ys (Or.inr hq),mixed_project] at h
  simpa using h

/-- Three directions may overlap pairwise in many places. -/
theorem third_isolation (b : Piece m) (bs : List (Piece m))
    (hf : flatOutput (b::bs)) (u v w x : Word m)
    (hs : ∀ a ∈ bs, a.h u = zero a.d ∨ a.h v = zero a.d ∨ a.h w = zero a.d) :
    deriv (mixed b.f (b.h u) (b.h v)) (b.h w) (b.h x) = false := by
  suffices ∀ cs : List (Piece m), (∀ a ∈ cs, a.h u = zero a.d ∨
      a.h v = zero a.d ∨ a.h w = zero a.d) →
      mixed (board cs) u v (xorWord x w) = mixed (board cs) u v x by
    have h := hf u v (xorWord x w)
    have k := hf u v x
    rw [show b::bs=[b]++bs from rfl,mixed_append,mixed_project,this bs hs,b.lin.add] at h
    rw [show b::bs=[b]++bs from rfl,mixed_append,mixed_project] at k
    unfold deriv
    have bit : ∀ a b c : Bool, (a ^^ c) = false → (b ^^ c) = false → (a ^^ b) = false := by decide
    exact bit _ _ _ h k
  intro cs
  induction cs with
  | nil => intro; rfl
  | cons a as ih =>
    intro hh
    rw [show a::as=[a]++as from rfl,mixed_append,mixed_append,
      mixed_project,mixed_project,ih (fun z hz => hh z (by simp [hz])),a.lin.add]
    rcases hh a (by simp) with h|h|h <;> simp [mixed,deriv,h]

theorem dim_subset {P Q : Word d → Prop} (hp : Sub P) (hq : Sub Q)
    (hi : ∀ x, P x → Q x) : dimS P ≤ dimS Q := by
  have h : sizeOfSet P ≤ sizeOfSet Q := by
    apply total_mono
    intro x
    by_cases hx : P x
    · simp [mark,hx,hi _ hx]
    · simp [mark,hx]
  rw [(dimS_spec hp).2,(dimS_spec hq).2] at h
  exact Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) lt)

theorem dim_line {P : Word d → Prop} (hp : Sub P) (z : Word d)
    (hl : ∀ x, P x → x = zero d ∨ x = z) : dimS P ≤ 1 := by
  have h : sizeOfSet P ≤ 2^1 := by
    apply Nat.le_trans (m := total (fun x => mark (zero d = x) + mark (z = x)))
    · apply total_mono
      intro x
      by_cases hx : P x
      · rcases hl x hx with h | h <;> subst x <;> simp [mark,hx]
      · simp [mark,hx]
    · rw [total_add,singleton,singleton]; decide
  rw [(dimS_spec hp).2] at h
  exact Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) lt)

theorem dim_positive {P : Word d → Prop} (hp : Sub P) (hn : 0 < dimS P) :
    ∃ x, P x ∧ x ≠ zero d := by
  apply Classical.byContradiction
  intro neg
  have e : P = fun x => zero d = x := by
    funext x
    apply propext
    exact ⟨fun hx => Classical.byContradiction (fun h => neg ⟨_,hx,Ne.symm h⟩),
      fun h => h ▸ hp.z⟩
  have h : sizeOfSet P = 1 := by rw [e]; exact singleton _
  unfold dimS at hn
  rw [h] at hn
  exact (by decide : ¬0 < Nat.log2 1) hn

/-- A projected flat either has dimension at most k, or has no
    identically vanishing mixed second difference on an independent pair. -/
def StrongAt (k : Nat) (b : Piece m) :=
  dimS (reach b []) ≤ k ∨
  ∀ u v, reach b [] u → reach b [] v → u ≠ zero b.d → v ≠ zero b.d → u ≠ v →
    ∃ x, mixed b.f u v (b.h x) = true

theorem two_sided_small (xs ys : List (Piece m)) (b : Piece m)
    (hf : flatOutput (xs++b::ys)) {k : Nat} (hk : 1 ≤ k) (hs : StrongAt k b)
    (hu : 0 < dimS (reach b xs)) (hv : 0 < dimS (reach b ys)) :
    dimS (reach b xs) ≤ k ∧ dimS (reach b ys) ≤ k := by
  have mono (zs : List (Piece m)) (x) (h : reach b zs x) : reach b [] x := by
    obtain ⟨u,_,he⟩ := h
    exact ⟨u,fun _ h => (List.not_mem_nil h).elim,he⟩
  rcases hs with small|sep
  · have bound (zs : List (Piece m)) := Nat.le_trans
      (dim_subset (reach_sub b zs) (reach_sub b []) (mono zs)) small
    exact ⟨bound xs,bound ys⟩
  have equal (x y) (hx : reach b xs x) (hy : reach b ys y)
      (xn : x ≠ zero b.d) (yn : y ≠ zero b.d) : x = y := by
    apply Classical.byContradiction
    intro h
    obtain ⟨z,hz⟩ := sep x y (mono xs _ hx) (mono ys _ hy) xn yn h
    rw [mixed_on_projection xs ys b hf hx hy z] at hz
    contradiction
  obtain ⟨x,hx,xn⟩ := dim_positive (reach_sub _ _) hu
  obtain ⟨y,hy,yn⟩ := dim_positive (reach_sub _ _) hv
  constructor
  · apply Nat.le_trans (dim_line (reach_sub b xs) y _) hk
    intro w hw
    by_cases wn : w = zero b.d
    · exact .inl wn
    · exact .inr (equal w y hw hy wn yn)
  · apply Nat.le_trans (dim_line (reach_sub b ys) x _) hk
    intro w hw
    by_cases wn : w = zero b.d
    · exact .inl wn
    · exact .inr (equal x w hx hw xn wn).symm

end Slice.Block
