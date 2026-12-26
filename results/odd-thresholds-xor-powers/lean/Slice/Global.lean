import Slice.Spectrum

namespace Slice
variable {n m h d r : Nat}

/-- The entire family of outputs is determined on a single affine flat. -/
def GlobalCert (F : Word h → Word d → Word n) (x : Word h → Word n) (r : Nat) : Prop :=
  ∃ L : Word d → Word r,
    (∀ θ, L θ = zero r → ∀ z, F z θ = x z) ∧
    ∀ j : Word r, j ≠ zero r → ∃ a : Word d, a ≠ zero d ∧
      ∃ b : Bool, ∀ θ, dot j (L θ) = (dot a θ ^^ b)

theorem hit_fraction {B H M : Nat} (hm : B = M * 2^n) (hr : r < n)
    (hs : B < (H + M) * 2^r) : B ≤ H * 2^(r+1) := by
  have ht := Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide : 2 > 0) hr)
  rw [Nat.pow_succ, ← Nat.mul_assoc] at ht
  rw [Nat.add_mul] at hs
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  omega

def score (x : Word h → Word n) (y : Word n) (l : Word h) :=
  sq (walsh (fun z => signed (x z) y) l)

theorem fixed_score (F : Word h → Word d → Word n) (G : Word m → Word d) (M : Nat)
    (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M)
    (y : Word n) (l : Word h)
    (he : energy (fun z u => F z (G u)) y l < 2^m * n * (2 * 2^h))
    (x : Word h → Word n) (hr : r < n) (hc : GlobalCert F x r) :
    score x y l < 2^(r+2) * (n * 2^h) := by
  obtain ⟨L,hL,ha⟩ := hc
  have hs := syndrome_hits (fun u => L (G u)) M hp (by
    intro j hj
    obtain ⟨a,hne,b,eq⟩ := ha j hj
    simp only [eq]
    exact hb a hne b)
  have ht := hit_fraction hsize hr hs
  have hd : score x y l * total (fun u => ok (!iszero (L (G u)))) ≤
      energy (fun z u => F z (G u)) y l := by
    rw [← total_scale]
    apply total_mono
    intro u
    cases hz : iszero (L (G u)) with
    | false => simp [ok]
    | true =>
      have hx := hL (G u) ((iszero_iff _).mp hz)
      simp only [hx, Bool.not_true, show ok false = 1 by rfl, Nat.mul_one]
      exact Nat.le_refl _
  have h1 := Nat.mul_le_mul_left (score x y l) ht
  rw [← Nat.mul_assoc] at h1
  have h2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hd he) (Nat.two_pow_pos (r+1))
  apply Nat.lt_of_mul_lt_mul_right (a := 2^m)
  have eq : 2^(r+2) * (n * 2^h) * 2^m = 2^m * n * (2 * 2^h) * 2^(r+1) := by
    rw [Nat.pow_succ 2 (r+1)]; ac_rfl
  rw [eq]
  exact Nat.lt_of_le_of_lt h1 h2

theorem global_local (F : Word h → Word d → Word n) (G : Word m → Word d)
    (M : Nat) (hn : 0 < n) (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M) :
    ∃ y : Word n, ∃ l : Word h,
      (∀ (x : Word h → Word n) (rs : Word h → Nat), (∀ z, Certified (F z) (x z) (rs z)) →
        total (fun z => n - (rs z + bits (volume n (dist (x z) (oriented l z y))))) < 2 * 2^h) ∧
      (∀ (x : Word h → Word n) (r : Nat), r < n → GlobalCert F x r →
        score x y l < 2^(r+2) * (n * 2^h)) := by
  let p := fun z u => F z (G u)
  let c := fun z => cost M (countOut (p z))
  obtain ⟨y,l,hl,he⟩ := joint p hn c (fun z =>
    cost_mass M hp _ ((mass_count (p z)).trans hsize))
  refine ⟨y,l,?_,fun x _ hr hx => fixed_score F G M hp hsize hb y l he x hr hx⟩
  intro x rs hx
  apply Nat.lt_of_le_of_lt _ hl
  exact total_mono (fun z => undercharge _ _ _ _ _ (covers (F z) G M hp hsize hb _ (hx z)))

end Slice
