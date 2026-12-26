import Slice.BlockBase

/- Walk a cut through an XOR of disjoint blocks. Each side records attainable
   pairs (syndrome, adjusted change in the output). No rank assumption on the
   overall syndrome is needed. -/
namespace Slice.Block
open scoped Classical
variable {d r : Nat}

structure Part (d r : Nat) where
  f : Word d → Bool
  h : Word d → Word r
  slope : Word d
  cost : Nat
  lin : Lin h
  nl : Nonlinear f
  lower : Hard f cost

def delta (b : Part d r) (x : Word d) := (b.f x ^^ b.f (zero d)) ^^ dot b.slope x

@[simp] theorem delta_zero (b : Part d r) : delta b (zero d) = false := by
  rw [delta,dot_comm,dot_zero]; simp

theorem delta_diff (b : Part d r) (x y : Word d)
    (he : delta b x = (delta b y ^^ delta b (xorWord x y))) :
    Diff b.f x y := by
  unfold delta at he
  rw [dot_xor] at he
  unfold Diff
  generalize b.f x = u, b.f y = v, b.f (zero d) = w, b.f (xorWord x y) = t,
    dot b.slope x = e, dot b.slope y = k at *
  revert he
  clear b
  cases u <;> cases v <;> cases w <;> cases t <;> cases e <;> cases k <;> decide

abbrev Rel (r : Nat) := Word r → Bool → Prop

def dom (P : Rel r) (y : Word r) := ∃ z, P y z

def origin : Rel r := fun y z => y = zero r ∧ z = false

def push (b : Part d r) (P : Rel r) : Rel r :=
  fun y z => ∃ x, P (xorWord y (b.h x)) (z ^^ delta b x)

def right : List (Part d r) → Rel r → Rel r
  | [], Q => Q
  | b::bs, Q => push b (right bs Q)

def left : List (Part d r) → Rel r → Rel r
  | [], P => P
  | b::bs, P => left bs (push b P)

def Compat (P Q : Rel r) := ∀ y u v, P y u → Q y v → u = v

structure Good (P : Rel r) : Prop where
  base : P (zero r) false
  sub : Sub (dom P)

theorem dom_push (b : Part d r) (P : Rel r) :
    dom (push b P) = grow (dom P) b.h := by
  funext y
  apply propext
  constructor
  · rintro ⟨z,x,h⟩
    exact ⟨x,_,h⟩
  · rintro ⟨x,z,h⟩
    exact ⟨z ^^ delta b x,x,by simpa using h⟩

theorem good_origin : Good (origin : Rel r) := by
  refine ⟨⟨rfl,rfl⟩,⟨⟨false,rfl,rfl⟩,?_⟩⟩
  rintro x y ⟨_,rfl,_⟩ ⟨_,rfl,_⟩
  exact ⟨false,selfAdd _,rfl⟩

theorem good_push (b : Part d r) {P : Rel r} (hp : Good P) : Good (push b P) := by
  refine ⟨⟨zero d,?_⟩,?_⟩
  · simpa [b.lin.z] using hp.base
  · rw [dom_push]; exact sub_grow hp.sub b.lin

theorem good_right (bs : List (Part d r)) {Q : Rel r} (hq : Good Q) :
    Good (right bs Q) := by
  induction bs with
  | nil => exact hq
  | cons b _ ih => exact good_push b ih

theorem move_cut (b : Part d r) {P Q : Rel r} (hc : Compat P (push b Q)) :
    Compat (push b P) Q := by
  rintro y u v ⟨x,h⟩ hv
  have he := hc _ _ (v ^^ delta b x) h ⟨x,by simpa using hv⟩
  cases hd : delta b x <;> simpa [hd] using he

/-- The supports of the two compensating assignments overlap only at b. -/
theorem mixed_zero (b : Part d r) {P Q : Rel r} (hp : Good P) (hq : Good Q)
    (hc : Compat P (push b Q)) (x y : Word d)
    (hx : dom P (b.h x)) (hy : dom Q (b.h y)) : Diff b.f x y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have hx' := hc _ _ (delta b x) hu ⟨x,by simpa using hq.base⟩
  have hy' := move_cut b hc _ (delta b y) _ ⟨y,by simpa using hp.base⟩ hv
  have hxy := hc _ _ (v ^^ delta b (xorWord x y)) hu
    ⟨xorWord x y,by rw [b.lin.add,← assoc,selfAdd,zeroAdd]; simpa using hv⟩
  apply delta_diff
  rw [← hx',hy']
  exact hxy

/-- The block formulas are evaluated on disjoint input words. -/
def evaluate : List (Part d r) → List (Word d) → Word r × Bool
  | [], _ => (zero r,false)
  | b::bs, xs =>
    let x := xs.headD (zero d)
    let yz := evaluate bs xs.tail
    (xorWord yz.1 (b.h x), yz.2 ^^ delta b x)

theorem realize (bs : List (Part d r)) (y : Word r) (z : Bool)
    (hy : right bs origin y z) :
    ∃ xs : List (Word d), xs.length = bs.length ∧ evaluate bs xs = (y,z) := by
  induction bs generalizing y z with
  | nil =>
    obtain ⟨rfl,rfl⟩ := hy
    exact ⟨[],rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨x,hx⟩ := hy
    obtain ⟨xs,hl,he⟩ := ih _ _ hx
    exact ⟨x::xs,by simp [hl],by simp [evaluate,he]⟩

def OnKernel (bs : List (Part d r)) :=
  ∀ xs, xs.length = bs.length → (evaluate bs xs).1 = zero r → (evaluate bs xs).2 = false

theorem start_cut (bs : List (Part d r)) (h : OnKernel bs) :
    Compat origin (right bs origin) := by
  rintro y u v ⟨rfl,rfl⟩ hv
  obtain ⟨xs,hl,he⟩ := realize _ _ _ hv
  have hz := h xs hl (by rw [he])
  rw [he] at hz
  exact hz.symm

end Slice.Block
