import Slice.Audit

/- Transfer a tail estimate on signs to all affine certificates.
   T in the note is n * 2^h. All probabilities here are counts. -/
namespace Slice
variable {n m h d s r : Nat}

abbrev Board (n h : Nat) := Word h → Word n

def imbalanceSq (x y : Board n h) : Nat :=
  sq (((n * 2^h : Nat) : Int) - 2 * (total (fun z => dist (x z) (y z)) : Int))

def cutoff (n h j : Nat) := 16 * (j+5) * (n * 2^h)

def penalty (n h : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v => penalty n h k v + if cutoff n h k ≤ v then 2^(k+1) else 0

theorem penalty_le {k v : Nat} (hr : r < k) (hv : cutoff n h r ≤ v) :
    2^(r+1) ≤ penalty n h k v := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [penalty]
    by_cases he : r = k
    · subst r; rw [ite_eq_left hv]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem tail_transfer (F : Word h → Word d → Word n) (G : Word m → Word d) (M : Nat)
    (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M)
    (k : Nat) (hk : k ≤ n) (y : Board n h)
    (good : total (fun u => penalty n h k (imbalanceSq (fun z => F z (G u)) y)) < 2^m)
    (x : Board n h) (hr : r < k) (hc : GlobalCert F x r) :
    imbalanceSq x y < cutoff n h r := by
  apply Nat.lt_of_not_ge
  intro hbad
  obtain ⟨L,hL,ha⟩ := hc
  have hs := syndrome_hits (fun u => L (G u)) M hp (by
    intro j hj
    obtain ⟨a,hne,b,eq⟩ := ha j hj
    simp only [eq]
    exact hb a hne b)
  have ht := hit_fraction hsize (Nat.lt_of_lt_of_le hr hk) hs
  rw [Nat.mul_comm, ← total_scale] at ht
  apply Nat.not_le_of_gt good
  apply Nat.le_trans ht
  apply total_mono
  intro u
  cases hz : iszero (L (G u)) with
  | false => simp [ok]
  | true =>
    have hv : (fun z => F z (G u)) = x := funext (hL (G u) ((iszero_iff _).mp hz))
    rw [hv, show ok (!true) = 1 by rfl, Nat.mul_one]
    exact penalty_le hr hbad

/-- A family of candidate targets with a one-vector tail bound suffices.
    No independence between different output values is assumed. -/
theorem choose_tail (F : Word h → Word d → Word n) (G : Word m → Word d) (M : Nat)
    (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M)
    (k : Nat) (hk : k ≤ n) (Y : Word s → Board n h)
    (tail : ∀ x, total (fun i => penalty n h k (imbalanceSq x (Y i))) < 2^s) :
    ∃ i, ∀ x r, r < k → GlobalCert F x r → imbalanceSq x (Y i) < cutoff n h r := by
  let f := fun i u => penalty n h k (imbalanceSq (fun z => F z (G u)) (Y i))
  have he : total (fun i => total (f i)) < 2^s * 2^m := by
    rw [total_swap f, Nat.mul_comm]
    have hh := total_mono (fun u => show total (fun i => f i u) + 1 ≤ 2^s
      from tail (fun z => F z (G u)))
    rw [total_add, total_const, total_const] at hh
    have := Nat.two_pow_pos m
    omega
  obtain ⟨i,hi⟩ := small_point he
  exact ⟨i, fun x _ hr hx => tail_transfer F G M hp hsize hb k hk (Y i) hi x hr hx⟩


/-- Select against both costs by a single first moment. -/
theorem select_both (l g : Word s → Nat) (P K : Nat) (hp : 0 < P) (hk : 0 < K)
    (hl : total l < 2^s * K) (hg : 2 * total g < 2^s * P) :
    ∃ i, l i < 2 * K ∧ g i < P := by
  let f := fun i => P * l i + (2*K) * g i
  have h : total f < 2^s * (P * (2*K)) := by
    have h1 := Nat.mul_lt_mul_of_pos_left hl hp
    have h2 := Nat.mul_lt_mul_of_pos_left hg hk
    have he : P * (2^s*K) + K * (2^s*P) = 2^s * (P * (2*K)) := by
      rw [show P * (2^s*K) = K * (2^s*P) by ac_rfl, ← Nat.two_mul]; ac_rfl
    rw [← he]
    unfold f
    rw [total_add, total_scale, total_scale, show 2*K*total g = K*(2*total g) by ac_rfl]
    exact Nat.add_lt_add h1 h2
  obtain ⟨i,hi⟩ := small_point h
  refine ⟨i,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi),?_⟩
  rw [Nat.mul_comm P] at hi
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hi)

def UniformRows (Y : Word s → Board n h) : Prop :=
  ∀ (z : Word h) (c : Word n → Nat), total c < 2^n →
    total (fun i => c (Y i z)) < 2^s

theorem total_strict (f : Word s → Nat) (b : Nat) (h : ∀ i, f i < b) :
    total f < 2^s * b := by
  have ht := total_mono (fun i => show f i + 1 ≤ b from h i)
  rw [total_add, total_const, total_const] at ht
  have := Nat.two_pow_pos s
  omega

theorem joint_budget (F : Word h → Word d → Word n) (G : Word m → Word d)
    (M : Nat) (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M)
    (k : Nat) (Y : Word s → Board n h) (hu : UniformRows Y)
    (tail : ∀ x, 2 * total (fun i => penalty n h k (imbalanceSq x (Y i))) < 2^s) :
    ∃ i, (∀ (x : Board n h) (rs : Word h → Nat), (∀ z, Certified (F z) (x z) (rs z)) →
        total (fun z => n - (rs z + bits (volume n (dist (x z) (Y i z))))) < 2 * 2^h) ∧
      total (fun u => penalty n h k (imbalanceSq (fun z => F z (G u)) (Y i))) < 2^m := by
  let p := fun z u => F z (G u)
  let c := fun z => cost M (countOut (p z))
  let l := fun i => total (fun z => c z (Y i z))
  let f := fun i u => penalty n h k (imbalanceSq (fun z => p z u) (Y i))
  have hl : total l < 2^s * 2^h := by
    unfold l
    rw [total_swap (fun i z => c z (Y i z)), Nat.mul_comm]
    exact total_strict _ _ (fun z => hu z (c z) (cost_mass M hp _
      ((mass_count (p z)).trans hsize)))
  have hg : 2 * total (fun i => total (f i)) < 2^s * 2^m := by
    rw [total_swap f, Nat.mul_comm (2^s), ← total_scale]
    exact total_strict _ _ (fun u => tail (fun z => p z u))
  obtain ⟨i,hi,hg'⟩ := select_both l _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) hl hg
  refine ⟨i,?_,hg'⟩
  intro x rs hx
  exact Nat.lt_of_le_of_lt
    (total_mono (fun z => undercharge _ _ _ _ _ (covers (F z) G M hp hsize hb _ (hx z)))) hi


theorem tail_joint (F : Word h → Word d → Word n) (G : Word m → Word d)
    (M : Nat) (hp : 0 < M) (hsize : 2^m = M * 2^n) (hb : Bias G M)
    (k : Nat) (hk : k ≤ n) (Y : Word s → Board n h) (hu : UniformRows Y)
    (tail : ∀ x, 2 * total (fun i => penalty n h k (imbalanceSq x (Y i))) < 2^s) :
    ∃ i, (∀ (x : Board n h) (rs : Word h → Nat), (∀ z, Certified (F z) (x z) (rs z)) →
        total (fun z => n - (rs z + bits (volume n (dist (x z) (Y i z))))) < 2 * 2^h) ∧
      (∀ (x : Board n h) (r : Nat), r < k → GlobalCert F x r →
        imbalanceSq x (Y i) < cutoff n h r) := by
  obtain ⟨i,hl,hg⟩ := joint_budget F G M hp hsize hb k Y hu tail
  exact ⟨i,hl,fun x _ hr hx => tail_transfer F G M hp hsize hb k hk _ hg x hr hx⟩

theorem exact_charge (Y : Board n h) (rs : Word h → Nat)
    (hl : total (fun z => n - (rs z + bits (volume n (dist (Y z) (Y z))))) < 2 * 2^h) :
    2^h * n < total rs + 2 * 2^h := by
  have hd (v : Word n) : dist v v = 0 := by
    clear hl Y rs
    induction v <;> simp_all [dist]
  have hz (a : Nat) : volume a 0 = 1 := by
    induction a <;> simp_all [volume]
  simp only [hd, hz, show bits 1 = 0 by rfl, Nat.add_zero] at hl
  have he := total_mono (fun z => show n ≤ rs z + (n - rs z) by omega)
  rw [total_const,total_add] at he
  omega

theorem common_exact_charge (Y : Board n h)
    (hl : total (fun z => n - (r + bits (volume n (dist (Y z) (Y z))))) < 2 * 2^h) :
    n ≤ r+1 := by
  have he := exact_charge Y (fun _ => r) hl
  rw [total_const, Nat.mul_comm 2, ← Nat.mul_add] at he
  have := Nat.lt_of_mul_lt_mul_left he
  omega

end Slice
