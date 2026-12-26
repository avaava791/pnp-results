import Slice.Sum

namespace Slice.Block
open scoped Classical
variable {d r k : Nat}

/-- A lower bound on 2d - dim P - dim D, where the derivatives in D
    are constant on P. The optional flag forces those constants to be zero. -/
def CoreBound (f : Word d → Bool) (k : Nat) (fixed : Bool) : Prop :=
  ∀ P D : Word d → Prop, Sub P → Sub D → (∀ y, D y → P y) →
    (∀ x y, P x → D y → Diff f x y) →
    (fixed = true → ∀ y, D y → f y = f (zero d)) →
    2^k * (sizeOfSet P * sizeOfSet D) ≤ 2^d * 2^d

theorem cross_core {f : Word d → Bool} {L R : Word d → Prop} (hl : Sub L) (hr : Sub R)
    (hc : CoreBound f k false) (hd : ∀ x y, L x → R y → Diff f x y) :
    2^k * (sizeOfSet L * sizeOfSet R) ≤ 2^d * 2^d := by
  let U := fun z => ∃ x, L x ∧ R (xorWord z x)
  let V := fun w => L w ∧ R w
  have hu : Sub U := by
    constructor
    · exact ⟨zero d,hl.z,by simpa using hr.z⟩
    · rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
      exact ⟨xorWord a b,hl.add ha hb,by rw [shuffle]; exact hr.add hx hy⟩
  have hv : Sub V := ⟨⟨hl.z,hr.z⟩,fun hx hy => ⟨hl.add hx.1 hy.1,hr.add hx.2 hy.2⟩⟩
  have hu' (w) (hw : V w) : U w :=
    ⟨zero d,hl.z,by simpa using hw.2⟩
  have hm (z w) (hz : U z) (hw : V w) : Diff f z w := by
    obtain ⟨x,hx,hy⟩ := hz
    have he := hd _ _ (hl.add hx hw.1) hy
    have hf := hd _ _ hx hy
    unfold Diff at he hf
    rw [comm z x,← assoc x x z,selfAdd,zeroAdd] at hf
    rw [comm z x,shuffle,selfAdd,zeroAdd,comm w z,hd x w hx hw.2] at he
    unfold Diff
    rw [he,hf]
    cases f x <;> cases f (xorWord x z) <;> cases f w <;> cases f (zero d) <;> rfl
  have hi : Lin (fun x : Word d => x) := ⟨rfl,fun _ _ => rfl⟩
  have hc' := hc U V hu hv hu' hm (by simp)
  have e : sizeOfSet U * sizeOfSet V = sizeOfSet R * sizeOfSet L :=
    restricted_grow_count hl hr hi
  rw [e,Nat.mul_comm (sizeOfSet R)] at hc'
  exact hc'

theorem grow_step (b : Part d r) {P Q : Rel r} (hp : Good P) (hq : Good Q)
    (hm : 2^k * (sizeOfSet (fun x => dom P (b.h x)) *
                   sizeOfSet (fun x => dom Q (b.h x))) ≤ 2^d * 2^d) :
    2^k * (width P * width Q) ≤ width (push b P) * width (push b Q) := by
  let K := fun U : Rel r => sizeOfSet (fun x => dom U (b.h x))
  have he (U : Rel r) (hu : Good U) : width (push b U) * K U = width U * 2^d := by
    unfold width
    rw [dom_push]
    exact grow_count hu.sub b.lin
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos d))
  calc
    _ = 2^k * ((width P * 2^d) * (width Q * 2^d)) := by ac_rfl
    _ = width (push b P) * width (push b Q) * (2^k * (K P * K Q)) := by
      rw [← he P hp,← he Q hq]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hm

theorem core_telescope (bs : List (Part d r)) {P Q : Rel r}
    (hp : Good P) (hq : Good Q) (hc : Compat P (right bs Q))
    (hb : ∀ b ∈ bs, CoreBound b.f k false) :
    2^(bs.length*k) * (width P * width Q) ≤ width (left bs P) * width (right bs Q) := by
  induction bs generalizing P with
  | nil => simp [left,right]
  | cons b bs ih =>
    have hp' := good_push b hp
    have hq' := good_right bs hq
    have step := grow_step b hp hq' (cross_core (sub_pre hp.sub b.lin) (sub_pre hq'.sub b.lin)
      (hb b (by simp)) (mixed_zero b hp hq' hc))
    have rest := ih hp' (move_cut b hc) (fun t ht => hb t (by simp [ht]))
    rw [List.length_cons,Nat.succ_mul,Nat.pow_add,left,right]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (width_pos hp') (width_pos hq'))
    calc
      _ = (2^k * (width P * width (right bs Q))) *
          (2^(bs.length*k) * (width (push b P) * width Q)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul step rest
      _ = _ := by ac_rfl

theorem core_lower (bs : List (Part d r)) (hc : OnKernel bs)
    (hb : ∀ b ∈ bs, CoreBound b.f k false) : bs.length * k ≤ 2*r := by
  have h := core_telescope bs good_origin good_origin (start_cut bs hc) hb
  rw [width_origin, Nat.one_mul,Nat.mul_one] at h
  have he := Nat.le_trans h (Nat.mul_le_mul (width_le _) (width_le _))
  rw [← Nat.pow_add, ← Nat.two_mul] at he
  exact Nat.le_of_not_lt (fun hlt => Nat.not_lt_of_ge he (Nat.pow_lt_pow_right (by decide) hlt))

theorem first_charge (b : Part d r) {Q : Rel r} (hq : Good Q)
    (hc : Compat origin (push b Q)) (hz : b.slope = zero d)
    (hb : CoreBound b.f k true) :
    2^k * (width (origin : Rel r) * width Q) ≤ width (push b origin) * width (push b Q) := by
  let L := fun x => dom origin (b.h x)
  let R := fun x => dom Q (b.h x)
  have he (x) (hx : L x) : b.h x = zero r := by
    obtain ⟨_,h,_⟩ := hx
    exact h
  have hs (x) (hx : L x) : R x := ⟨false,by rw [he x hx]; exact hq.base⟩
  have hd (x) (hx : L x) : b.f x = b.f (zero d) := by
    have he' := hc _ _ (delta b x) good_origin.base
      ⟨x,by rw [he x hx]; simpa using hq.base⟩
    rw [delta,hz,dot_zero,Bool.xor_false] at he'
    cases ha : b.f x <;> cases hb' : b.f (zero d) <;> simp [ha,hb'] at he' ⊢
  have hm (x y) (hx : R x) (hy : L y) : Diff b.f x y := by
    unfold Diff
    rw [comm,mixed_zero b good_origin hq hc y x hy hx,Bool.xor_comm (b.f y)]
  have hi := hb _ _ (sub_pre hq.sub b.lin) (sub_pre good_origin.sub b.lin) hs hm (fun _ => hd)
  rw [Nat.mul_comm (sizeOfSet _)] at hi
  exact grow_step b good_origin hq hi

theorem constant_lower {k₀ : Nat} (b : Part d r) (bs : List (Part d r))
    (hc : OnKernel (b::bs)) (hz : b.slope = zero d)
    (hfirst : CoreBound b.f k₀ true) (hb : ∀ t ∈ bs, CoreBound t.f k false) :
    k₀ + bs.length * k ≤ 2*r := by
  have h := start_cut _ hc
  have hp := good_push b good_origin
  have hq := good_right bs good_origin
  have step := first_charge b hq h hz hfirst
  have rest := core_telescope bs hp good_origin (move_cut b h) hb
  rw [width_origin,Nat.one_mul] at step
  rw [width_origin,Nat.mul_one] at rest
  have he : 2^(k₀+bs.length*k) ≤ 2^r * 2^r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (width_pos hp) (width_pos hq))
    rw [Nat.pow_add]
    calc
      _ = (2^k₀ * width (right bs origin)) * (2^(bs.length*k) * width (push b origin)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul step rest
      _ = (width (left bs (push b origin)) * width (push b (right bs origin))) *
          (width (push b origin) * width (right bs origin)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (width_le _) (width_le _))
  rw [← Nat.pow_add,← Nat.two_mul] at he
  exact Nat.le_of_not_lt (fun hlt => Nat.not_lt_of_ge he (Nat.pow_lt_pow_right (by decide) hlt))

end Slice.Block
