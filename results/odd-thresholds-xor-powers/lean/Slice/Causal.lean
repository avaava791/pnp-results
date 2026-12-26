import Slice.Audit

namespace Slice
open scoped Classical
variable {d n r : Nat}

/-- At every node the next bit is predicted from the actual prefix. -/
inductive Causal : Nat → Type
  | done : Causal 0
  | step {k : Nat} (guess : Bool) (continuation : Bool → Causal k) : Causal (k+1)

def errors : {k : Nat} → Causal k → Word k → Nat
  | 0, _, _ => 0
  | _+1, .step g f, .cons b x => errors (f b) x + (if b = g then 0 else 1)

def Closed3 (A : Word d → Prop) : Prop :=
  ∀ x y z, A x → A y → A z → A (xorWord x (xorWord y z))

theorem tests_zero (v : Word d) (hv : ∀ j, j ≠ zero d → dot j v = false) :
    v = zero d := by
  have hf (j : Word d) : dot j v = false := by
    by_cases he : j = zero d
    · rw [he, dot_zero]
    · exact hv j he
  have hh := orthogonal v
  by_cases ht : v = zero d
  · exact ht
  · have hz : iszero v = false := by cases e : iszero v; rfl; exact (ht ((iszero_iff _).mp e)).elim
    simp only [hf, total_const, hz, Bool.not_false, show ok false = 1 by rfl,
      show ok true = 0 by rfl] at hh
    have := Nat.two_pow_pos d
    omega

theorem syndrome_closed (L : Word d → Word r)
    (ha : ∀ j : Word r, j ≠ zero r → ∃ a : Word d, a ≠ zero d ∧
      ∃ b : Bool, ∀ θ, dot j (L θ) = (dot a θ ^^ b)) :
    Closed3 (fun θ => L θ = zero r) := by
  intro x y z hx hy hz
  apply tests_zero
  intro j hj
  obtain ⟨a,_,b,he⟩ := ha j hj
  have h (u : Word d) (hu : L u = zero r) : dot a u = b := by
    have h0 := he u
    rw [hu, dot_comm, dot_zero] at h0
    cases g : dot a u <;> cases b <;> simp [g] at h0 ⊢
  rw [he, dot_xor, dot_xor, h x hx, h y hy, h z hz]
  cases b <;> rfl

theorem shift_sum (w : Word d) (f : Word d → Nat) :
    total (fun v => f (xorWord v w)) = total f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [total, xorWord, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, ih (fun x => f (.cons true x)), ih (fun x => f (.cons false x))] <;>
      first | rfl | exact Nat.add_comm _ _

noncomputable def sizeOfSet (A : Word d → Prop) := total (fun v => mark (A v))

theorem empty_mass (A : Word d → Prop) (h : ¬∃ v, A v) : sizeOfSet A = 0 := by
  have hn (v : Word d) : ¬ A v := fun hv => h ⟨v,hv⟩
  unfold sizeOfSet
  simp [mark, hn, total_const]

theorem fiber_le (A : Word (d+1) → Prop) (h : Closed3 A) (g : Bool)
    (hg : ∃ v, A (.cons (!g) v)) :
    sizeOfSet (fun v => A (.cons g v)) ≤ sizeOfSet (fun v => A (.cons (!g) v)) := by
  by_cases ex : ∃ v, A (.cons g v)
  · obtain ⟨y,hy⟩ := ex
    obtain ⟨z,hz⟩ := hg
    unfold sizeOfSet
    rw [← shift_sum (xorWord y z) (fun v => mark (A (.cons (!g) v)))]
    apply total_mono
    intro v
    have h1 : A (.cons g v) → A (.cons (!g) (xorWord v (xorWord y z))) := by
      intro hv
      have := h _ _ _ hv hy hz
      cases g <;> simpa [xorWord] using this
    unfold mark
    split
    · rename_i hx; rw [ite_eq_left (h1 hx)]; exact Nat.le_refl _
    · exact Nat.zero_le _
  · rw [empty_mass _ ex]; exact Nat.zero_le _

theorem causal_count (p : Causal d) (A : Word d → Prop) (h : Closed3 A)
    (e : Nat) (hs : ∀ x, A x → errors p x ≤ e) : sizeOfSet A ≤ 2^e := by
  induction p generalizing e with
  | done =>
    unfold sizeOfSet
    simp only [total, mark]
    have := Nat.two_pow_pos e
    split <;> omega
  | @step k g f ih =>
    let B := fun b (x : Word k) => A (.cons b x)
    have hb (b : Bool) : Closed3 (B b) := by
      intro x y z hx hy hz
      have hh := h (.cons b x) (.cons b y) (.cons b z) hx hy hz
      unfold B
      cases b <;> simpa [xorWord] using hh
    have he : sizeOfSet A = sizeOfSet (B g) + sizeOfSet (B (!g)) := by
      unfold sizeOfSet B
      rw [total]
      cases g <;> first | rfl | exact Nat.add_comm _ _
    rw [he]
    by_cases hn : ∃ x, B (!g) x
    · have cmp := fiber_le A h g hn
      change sizeOfSet (B g) ≤ sizeOfSet (B (!g)) at cmp
      have herr (x : Word k) (hx : B (!g) x) : errors (f (!g)) x + 1 ≤ e := by
        have := hs (.cons (!g) x) hx
        cases g <;> simpa [errors] using this
      obtain ⟨x,hx⟩ := hn
      have := herr x hx
      cases e with
      | zero => omega
      | succ e =>
        have hi := ih (!g) _ (hb (!g)) e (fun v hv => Nat.le_of_succ_le_succ (herr v hv))
        rw [Nat.pow_succ]; omega
    · rw [empty_mass _ hn, Nat.add_zero]
      exact ih g _ (hb g) e (fun x hx => by simpa [errors] using hs (.cons g x) hx)

/-- A verifier that accepts only histories with at most e local errors
    cannot certify acceptance with fewer than d-e affine constraints. -/
theorem causal_barrier (F : Word d → Word n) (x : Word n) (p : Causal d) (e : Nat)
    (sound : ∀ θ, F θ = x → errors p θ ≤ e) (cert : Certified F x r) : d ≤ r + e := by
  obtain ⟨L,hl,ha⟩ := cert
  have hc := causal_count p _ (syndrome_closed L ha) e (fun θ h => sound θ (hl θ h))
  have hm : total (fun θ => ok (!iszero (L θ))) ≤ 2^e := by
    apply Nat.le_trans _ hc
    apply total_mono
    intro θ
    cases h : iszero (L θ) with
    | false => exact Nat.zero_le _
    | true => simp [mark, ok, (iszero_iff _).mp h]
  have hh := Nat.mul_le_mul_left (2^r) hm
  rw [flat_size L ha, ← Nat.pow_add] at hh
  exact Nat.le_of_not_lt (fun hl => Nat.not_lt_of_ge hh (Nat.pow_lt_pow_right (by decide) hl))

end Slice
