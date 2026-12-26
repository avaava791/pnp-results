import Slice.Extremal

/-! Finite avoidance of failed tests. Each nonempty failure set must
fix the output of some surjective linear map. The map can depend on
the test and the set need not be a whole coset of its kernel. -/
namespace Slice.UnionBound
open Slice.Block Slice.SeedGuard
open scoped Classical

/-- Multiply through by the number of possible images. This bound also
holds when the event is empty and the target has larger dimension than
the domain. -/
theorem fiber_bound {N t : Nat} (B : Word N → Prop)
    (rank : (∃ x, B x) → ∃ L : Word N → Word t, Lin L ∧
      (∀ y, ∃ u, L u = y) ∧ ∀ x y, B x → B y → L x = L y) :
    2^t * sizeOfSet B ≤ 2^N := by
  by_cases hit : ∃ x, B x
  · obtain ⟨L,l,onto,same⟩ := rank hit
    obtain ⟨a,ha⟩ := hit
    have image : project (all N) L = all t := by
      funext y
      obtain ⟨u,hu⟩ := onto y
      exact propext ⟨fun _ => trivial,fun _ => ⟨u,trivial,hu.symm⟩⟩
    have dim := rank_nullity (all_sub N) l
    rw [image,all_dim,all_dim] at dim
    have mass : sizeOfSet B ≤ sizeOfSet (trim (all N) L) := by
      unfold sizeOfSet
      rw [← shift_sum a (fun x => mark (B x))]
      apply total_mono
      intro x
      by_cases hx : B (xorWord x a)
      · have e := same _ _ hx ha
        rw [l.add] at e
        have z : L x = zero t := by
          simpa only [cancel,selfAdd] using congrArg (fun y => xorWord y (L a)) e
        have h : trim (all N) L x := ⟨trivial,z⟩
        simp [mark,h,hx]
      · simp [mark,hx]
    apply Nat.le_trans (Nat.mul_le_mul_left _ mass)
    rw [(dimS_spec (trim_sub (all_sub N) l)).2,← Nat.pow_add,Nat.add_comm t,dim]
    exact Nat.le_refl _
  · rw [empty_mass B hit,Nat.mul_zero]
    exact Nat.zero_le _

/-- The union bound is an exact integer mass comparison. No
independence between different failed tests is needed. -/
theorem avoid {N s t : Nat} (gap : s < t) (bad : Word s → Word N → Prop)
    (rank : ∀ c, (∃ x, bad c x) → ∃ L : Word N → Word t, Lin L ∧
      (∀ y, ∃ u, L u = y) ∧ ∀ x y, bad c x → bad c y → L x = L y) :
    ∃ x, ∀ c, ¬bad c x := by
  have mass := total_mono (fun c => fiber_bound (bad c) (rank c))
  rw [total_scale,total_const] at mass
  have strict : 2^s * 2^N < 2^t * 2^N :=
    Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) gap) (Nat.two_pow_pos N)
  have limit := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt mass strict)
  unfold sizeOfSet at limit
  rw [total_swap (fun c x => mark (bad c x)),← Nat.mul_one (2^N)] at limit
  obtain ⟨x,hx⟩ := small_point limit
  refine ⟨x,fun c hc => ?_⟩
  have e := Nat.lt_of_le_of_lt (one_le_total (fun z => mark (bad z x)) c) hx
  simp [mark,hc] at e

open Slice.Interpolate

/-- Specialization to the counter construction's test-description
width and rank requirement. -/
theorem counters {N : Nat} (m : Nat)
    (bad : Word (20 * width m * (h m+1)) → Word N → Prop)
    (rank : ∀ c, (∃ x, bad c x) → ∃ L : Word N → Word (2^(h m - 3)), Lin L ∧
      (∀ y, ∃ u, L u = y) ∧ ∀ x y, bad c x → bad c y → L x = L y) :
    ∃ x, ∀ c, ¬bad c x :=
  avoid (probability_exponents m) bad rank

end Slice.UnionBound
