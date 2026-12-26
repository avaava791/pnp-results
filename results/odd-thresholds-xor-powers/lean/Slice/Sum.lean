import Slice.Flags
import Slice.BlockLocal

namespace Slice.Block
open scoped Classical
variable {d r : Nat}

noncomputable def width (P : Rel r) := sizeOfSet (dom P)

theorem width_le (P : Rel r) : width P ≤ 2^r := by
  apply Nat.le_trans (m := total (fun _ : Word r => 1))
  · apply total_mono
    intro x
    unfold mark
    split <;> decide
  · simp [total_const]

theorem width_pos {P : Rel r} (hp : Good P) : 0 < width P := by
  rw [show 0 < width P ↔ 1 ≤ width P from Iff.rfl, ← singleton (zero r)]
  apply total_mono
  intro x
  unfold mark
  split
  · rename_i he
    subst x
    simp [hp.sub.z]
  · exact Nat.zero_le _

theorem width_origin : width (origin : Rel r) = 1 := by
  have hd : dom (origin : Rel r) = (fun y => zero r = y) := by
    funext y
    simp [dom,origin,eq_comm]
  unfold width sizeOfSet
  rw [hd]
  exact singleton _

theorem cut_bound (b : Part d r) {P Q : Rel r}
    (hp : Good P) (hq : Good Q) (hc : Compat P (push b Q)) :
    2^(max 2 b.cost) * (width P * width Q) ≤ width (push b P) * width (push b Q) := by
  let K := fun U : Rel r => sizeOfSet (fun x => dom U (b.h x))
  have he (U : Rel r) (hu : Good U) : width (push b U) * K U = width U * 2^d := by
    unfold width
    rw [dom_push]
    exact grow_count hu.sub b.lin
  have hm : 2^(max 2 b.cost) * (K P * K Q) ≤ 2^d * 2^d :=
    local_charge (sub_pre hp.sub b.lin) (sub_pre hq.sub b.lin) b.nl (charge_max b.nl b.lower) (mixed_zero b hp hq hc)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos d))
  calc
    _ = 2^(max 2 b.cost) * ((width P * 2^d) * (width Q * 2^d)) := by ac_rfl
    _ = width (push b P) * width (push b Q) * (2^(max 2 b.cost) * (K P * K Q)) := by
      rw [← he P hp,← he Q hq]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hm

def budget (bs : List (Part d r)) := (bs.map (fun b => max 2 b.cost)).sum

theorem telescope (bs : List (Part d r)) {P Q : Rel r}
    (hp : Good P) (hq : Good Q) (hc : Compat P (right bs Q)) :
    2^(budget bs) * (width P * width Q) ≤ width (left bs P) * width (right bs Q) := by
  induction bs generalizing P with
  | nil => simp [budget,left,right]
  | cons b bs ih =>
    have hp' := good_push b hp
    have hq' := good_right bs hq
    have step := cut_bound b hp hq' hc
    have rest := ih hp' (move_cut b hc)
    have he : budget (b::bs) = max 2 b.cost + budget bs := by simp [budget]
    rw [he,Nat.pow_add,left,right]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (width_pos hp') (width_pos hq'))
    calc
      _ = (2^(max 2 b.cost) * (width P * width (right bs Q))) *
          (2^budget bs * (width (push b P) * width Q)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul step rest
      _ = _ := by ac_rfl

theorem xor_direct_sum (bs : List (Part d r)) (hc : OnKernel bs) :
    budget bs ≤ 2*r := by
  have h := telescope bs good_origin good_origin (start_cut bs hc)
  rw [width_origin, Nat.one_mul,Nat.mul_one] at h
  have he := Nat.le_trans h (Nat.mul_le_mul (width_le _) (width_le _))
  rw [← Nat.pow_add, ← Nat.two_mul] at he
  exact Nat.le_of_not_lt (fun hlt => Nat.not_lt_of_ge he (Nat.pow_lt_pow_right (by decide) hlt))

theorem count_blocks (bs : List (Part d r)) (hc : OnKernel bs) : bs.length ≤ r := by
  have h : 2 * bs.length ≤ budget bs := by
    clear hc
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have he : budget (b::bs) = max 2 b.cost + budget bs := by simp [budget]
      rw [he,List.length_cons]
      omega
  have := xor_direct_sum bs hc
  omega

theorem common_cost (bs : List (Part d r)) (hc : OnKernel bs)
    (k : Nat) (hk : ∀ b ∈ bs, k ≤ b.cost) :
    bs.length * max 2 k ≤ 2*r := by
  apply Nat.le_trans _ (xor_direct_sum bs hc)
  clear hc
  induction bs with
  | nil => simp [budget]
  | cons b bs ih =>
    have he : budget (b::bs) = max 2 b.cost + budget bs := by simp [budget]
    rw [he,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (by have := hk b (by simp); omega) (ih (fun x hx => hk x (by simp [hx])))

end Slice.Block
