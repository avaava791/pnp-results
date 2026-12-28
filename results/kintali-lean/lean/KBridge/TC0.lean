import NC1Level

/-!
# `TC⁰ ⊆ NC¹` (Kintali, Section 6, "Simulating TC⁰ by bounded fan-in circuits")

A constant-depth circuit over unbounded fan-in AND, OR and majority (with negation and
constants) is converted into a fan-in-two formula (Fortnow's `NC1.Formula`) whose depth is
`O(log F)` per level, `F` the largest fan-in. AND and OR become balanced trees; a majority gate
of `k` inputs becomes a carry-save (Wallace) tree of 3-to-2 compressors, a ripple-carry adder
and a comparison with `⌈k/2⌉`, of depth `O(log k)`, as in the paper.
-/

noncomputable section
namespace KBridge.TC0
open Finset NC1

variable {n : ℕ}

/-! ## Gadgets -/

def fAnd (a b : Formula n) : Formula n := .gate (fun x y => x && y) a b
def fOr (a b : Formula n) : Formula n := .gate (fun x y => x || y) a b
def fXor (a b : Formula n) : Formula n := .gate (fun x y => xor x y) a b
def fNot (a : Formula n) : Formula n := .gate (fun x _ => !x) a a
def ff : Formula n := .const false
def tt : Formula n := .const true

/-- The majority of three. -/
def maj3 (a b c : Formula n) : Formula n := fOr (fAnd a b) (fAnd c (fOr a b))
/-- The parity of three. -/
def xor3 (a b c : Formula n) : Formula n := fXor (fXor a b) c

@[simp] theorem eval_fAnd (a b : Formula n) (x) : (fAnd a b).eval x = (a.eval x && b.eval x) := rfl
@[simp] theorem eval_fOr (a b : Formula n) (x) : (fOr a b).eval x = (a.eval x || b.eval x) := rfl
@[simp] theorem eval_fXor (a b : Formula n) (x) : (fXor a b).eval x = xor (a.eval x) (b.eval x) := rfl
@[simp] theorem eval_fNot (a : Formula n) (x) : (fNot a).eval x = !(a.eval x) := rfl
@[simp] theorem eval_ff (x : Cube n) : (ff : Formula n).eval x = false := rfl
@[simp] theorem eval_tt (x : Cube n) : (tt : Formula n).eval x = true := rfl

theorem depth_gate (op) (a b : Formula n) : (Formula.gate op a b).depth = max a.depth b.depth + 1 :=
  rfl

theorem depth_maj3 {a b c : Formula n} {D : ℕ} (ha : a.depth ≤ D) (hb : b.depth ≤ D)
    (hc : c.depth ≤ D) : (maj3 a b c).depth ≤ D + 3 := by
  simp only [maj3, fOr, fAnd, depth_gate]; omega

theorem depth_xor3 {a b c : Formula n} {D : ℕ} (ha : a.depth ≤ D) (hb : b.depth ≤ D)
    (hc : c.depth ≤ D) : (xor3 a b c).depth ≤ D + 2 := by
  simp only [xor3, fXor, depth_gate]; omega

/-- `[maj3] * 2 + [xor3] = a + b + c` for bits. -/
theorem maj_xor (a b c : Bool) :
    2 * (if (a && b || c && (a || b)) then 1 else 0) + (if xor (xor a b) c then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Balanced trees for AND and OR -/

theorem clog_half (m : ℕ) (hm : 2 ≤ m) : Nat.clog 2 ((m + 1) / 2) + 1 = Nat.clog 2 m := by
  rw [Nat.clog_of_two_le one_lt_two hm, show m + 2 - 1 = m + 1 by omega]

/-- A balanced tree of `op` over `k` formulas, `e` for `k = 0`. -/
def bal (op : Bool → Bool → Bool) (e : Formula n) : (k : ℕ) → (Fin k → Formula n) → Formula n
  | 0, _ => e
  | 1, f => f 0
  | k + 2, f =>
    .gate op (bal op e ((k + 3) / 2) fun i => f ⟨i, by omega⟩)
      (bal op e ((k + 2) / 2) fun i => f ⟨i + (k + 3) / 2, by omega⟩)
  termination_by k => k
  decreasing_by all_goals omega

theorem depth_bal (op) (e : Formula n) (he : e.depth = 0) :
    ∀ (k : ℕ) (f : Fin k → Formula n) (D : ℕ), (∀ i, (f i).depth ≤ D) →
      (bal op e k f).depth ≤ D + Nat.clog 2 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f D hf
    match k, ih, f, hf with
    | 0, _, f, _ => simp [bal, he]
    | 1, _, f, hf => simpa [bal] using hf 0
    | k + 2, ih, f, hf =>
      rw [bal, depth_gate]
      have h1 := ih ((k + 3) / 2) (by omega) (fun i => f ⟨i, by omega⟩) D fun i => hf _
      have h2 := ih ((k + 2) / 2) (by omega) (fun i => f ⟨i + (k + 3) / 2, by omega⟩) D
        fun i => hf _
      have h3 : Nat.clog 2 ((k + 2) / 2) ≤ Nat.clog 2 ((k + 3) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have h4 := clog_half (k + 2) (by omega)
      have h5 : (k + 2 + 1) / 2 = (k + 3) / 2 := rfl
      rw [h5] at h4
      omega

theorem eval_bal_and :
    ∀ (k : ℕ) (f : Fin k → Formula n) (x : Cube n),
      (bal (fun a b => a && b) tt k f).eval x = true ↔ ∀ i, (f i).eval x = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f x
    match k, ih, f with
    | 0, _, f => simp [bal, Formula.eval]
    | 1, _, f =>
      simp only [bal]
      exact ⟨fun h i => by rwa [Subsingleton.elim i 0], fun h => h 0⟩
    | k + 2, ih, f =>
      rw [bal]
      simp only [Formula.eval, Bool.and_eq_true]
      rw [ih _ (by omega), ih _ (by omega)]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : (i : ℕ) < (k + 3) / 2
        · exact h1 ⟨i, hi⟩
        · have := h2 ⟨i - (k + 3) / 2, by omega⟩
          simp only at this
          convert this using 3; ext; simp; omega
      · intro h; exact ⟨fun i => h _, fun i => h _⟩

theorem eval_bal_or :
    ∀ (k : ℕ) (f : Fin k → Formula n) (x : Cube n),
      (bal (fun a b => a || b) ff k f).eval x = true ↔ ∃ i, (f i).eval x = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f x
    match k, ih, f with
    | 0, _, f => simp [bal, Formula.eval]
    | 1, _, f =>
      simp only [bal]
      exact ⟨fun h => ⟨0, h⟩, fun ⟨i, h⟩ => by rwa [Subsingleton.elim i 0] at h⟩
    | k + 2, ih, f =>
      rw [bal]
      simp only [Formula.eval, Bool.or_eq_true]
      rw [ih _ (by omega), ih _ (by omega)]
      constructor
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      · rintro ⟨i, h⟩
        by_cases hi : (i : ℕ) < (k + 3) / 2
        · exact Or.inl ⟨⟨i, hi⟩, h⟩
        · refine Or.inr ⟨⟨i - (k + 3) / 2, by omega⟩, ?_⟩
          convert h using 3; ext; simp; omega

/-! ## Numbers as lists of bit formulas -/

/-- A number: its `i`-th bit is a formula. Only the first `W` bits are read. -/
abbrev Num (n : ℕ) := ℕ → Formula n

def bv (b : Bool) : ℕ := if b then 1 else 0

theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

/-- The value of the first `W` bits. -/
def val (x : Cube n) (W : ℕ) (v : Num n) : ℕ := ∑ i ∈ range W, 2 ^ i * bv ((v i).eval x)

theorem val_succ (x : Cube n) (W : ℕ) (v : Num n) :
    val x (W + 1) v = val x W v + 2 ^ W * bv ((v W).eval x) := by
  simp [val, sum_range_succ]

theorem val_lt (x : Cube n) (W : ℕ) (v : Num n) : val x W v < 2 ^ W := by
  induction W with
  | zero => simp [val]
  | succ W ih =>
    rw [val_succ, pow_succ]
    have := bv_le ((v W).eval x)
    nlinarith

def zeroN : Num n := fun _ => ff

theorem val_zeroN (x : Cube n) (W : ℕ) : val x W (zeroN : Num n) = 0 := by
  simp [val, zeroN, bv]

/-- The two outputs of a 3-to-2 compressor. -/
def csaS (a b c : Num n) : Num n := fun i => xor3 (a i) (b i) (c i)
def csaT (a b c : Num n) : Num n
  | 0 => ff
  | j + 1 => maj3 (a j) (b j) (c j)

theorem bits3 (x : Cube n) (a b c : Formula n) :
    2 * bv ((maj3 a b c).eval x) + bv ((xor3 a b c).eval x) =
      bv (a.eval x) + bv (b.eval x) + bv (c.eval x) := by
  simp only [maj3, xor3, bv, eval_fOr, eval_fAnd, eval_fXor]
  exact maj_xor _ _ _

theorem csa_identity (x : Cube n) (a b c : Num n) (W : ℕ) :
    val x W (csaS a b c) + val x W (csaT a b c) +
      2 ^ W * bv ((csaT a b c W).eval x) =
    val x W a + val x W b + val x W c := by
  induction W with
  | zero => simp [val, csaT, bv]
  | succ W ih =>
    simp only [val_succ]
    have h := bits3 x (a W) (b W) (c W)
    have e : csaT a b c (W + 1) = maj3 (a W) (b W) (c W) := rfl
    rw [e, pow_succ]
    have e2 : csaS a b c W = xor3 (a W) (b W) (c W) := rfl
    rw [e2]
    zify at ih h ⊢
    linear_combination ih + 2 ^ W * h

theorem csa_val (x : Cube n) (a b c : Num n) (W : ℕ)
    (h : val x W a + val x W b + val x W c < 2 ^ W) :
    val x W (csaS a b c) + val x W (csaT a b c) = val x W a + val x W b + val x W c := by
  have := csa_identity x a b c W
  have hb : bv ((csaT a b c W).eval x) = 0 := by
    rcases Nat.eq_zero_or_pos (bv ((csaT a b c W).eval x)) with h0 | h0
    · exact h0
    · exfalso; nlinarith
  rw [hb, mul_zero, add_zero] at this
  exact this

theorem depth_csaS {a b c : Num n} {D : ℕ} (ha : ∀ i, (a i).depth ≤ D) (hb : ∀ i, (b i).depth ≤ D)
    (hc : ∀ i, (c i).depth ≤ D) (i : ℕ) : (csaS a b c i).depth ≤ D + 3 :=
  le_trans (depth_xor3 (ha i) (hb i) (hc i)) (by omega)

theorem depth_csaT {a b c : Num n} {D : ℕ} (ha : ∀ i, (a i).depth ≤ D) (hb : ∀ i, (b i).depth ≤ D)
    (hc : ∀ i, (c i).depth ≤ D) (i : ℕ) : (csaT a b c i).depth ≤ D + 3 := by
  cases i with
  | zero => simp [csaT, ff, Formula.depth]
  | succ j => exact depth_maj3 (ha j) (hb j) (hc j)

/-! ## The Wallace tree -/

/-- Compress the numbers `g 0, …, g (k-1)` to two numbers with the same sum. -/
def wal : (k : ℕ) → (ℕ → Num n) → Num n × Num n
  | 0, _ => (zeroN, zeroN)
  | 1, g => (g 0, zeroN)
  | k + 2, g =>
    let p := wal ((k + 3) / 2) g
    let q := wal ((k + 2) / 2) fun i => g ((k + 3) / 2 + i)
    let u := csaS p.1 p.2 q.1
    let v := csaT p.1 p.2 q.1
    (csaS u v q.2, csaT u v q.2)
  termination_by k => k
  decreasing_by all_goals omega

theorem val_wal (x : Cube n) (W : ℕ) :
    ∀ (k : ℕ) (g : ℕ → Num n), ∑ i ∈ range k, val x W (g i) < 2 ^ W →
      val x W (wal k g).1 + val x W (wal k g).2 = ∑ i ∈ range k, val x W (g i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g hg
    match k, ih, g, hg with
    | 0, _, g, _ => simp [wal, val_zeroN]
    | 1, _, g, _ => simp [wal, val_zeroN]
    | k + 2, ih, g, hg =>
      have hsplit : ∑ i ∈ range (k + 2), val x W (g i) =
          ∑ i ∈ range ((k + 3) / 2), val x W (g i) +
            ∑ i ∈ range ((k + 2) / 2), val x W (g ((k + 3) / 2 + i)) := by
        conv_lhs => rw [show k + 2 = (k + 3) / 2 + (k + 2) / 2 by omega]
        rw [Finset.sum_range_add]
      rw [hsplit] at hg ⊢
      have hp := ih ((k + 3) / 2) (by omega) g (lt_of_le_of_lt (Nat.le_add_right _ _) hg)
      have hq := ih ((k + 2) / 2) (by omega) (fun i => g ((k + 3) / 2 + i))
        (lt_of_le_of_lt (Nat.le_add_left _ _) hg)
      rw [wal]
      simp only
      set p := wal ((k + 3) / 2) g
      set q := wal ((k + 2) / 2) fun i => g ((k + 3) / 2 + i)
      have h1 := csa_val x p.1 p.2 q.1 W (by omega)
      rw [csa_val x _ _ q.2 W (by omega)]
      omega

theorem depth_wal (D : ℕ) :
    ∀ (k : ℕ) (g : ℕ → Num n), (∀ i < k, ∀ j, (g i j).depth ≤ D) →
      (∀ j, ((wal k g).1 j).depth ≤ D + 6 * Nat.clog 2 k) ∧
        ∀ j, ((wal k g).2 j).depth ≤ D + 6 * Nat.clog 2 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g hg
    match k, ih, g, hg with
    | 0, _, g, _ => simp [wal, zeroN, ff, Formula.depth]
    | 1, _, g, hg => simpa [wal, zeroN, ff, Formula.depth] using hg 0 (by omega)
    | k + 2, ih, g, hg =>
      have h4 := clog_half (k + 2) (by omega)
      have h5 : (k + 2 + 1) / 2 = (k + 3) / 2 := rfl
      rw [h5] at h4
      have h3 : Nat.clog 2 ((k + 2) / 2) ≤ Nat.clog 2 ((k + 3) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      obtain ⟨p1, p2⟩ := ih ((k + 3) / 2) (by omega) g fun i hi => hg i (by omega)
      obtain ⟨q1, q2⟩ := ih ((k + 2) / 2) (by omega) (fun i => g ((k + 3) / 2 + i))
        fun i hi => hg _ (by omega)
      set E := D + 6 * Nat.clog 2 ((k + 3) / 2)
      have q1' : ∀ j, ((wal ((k + 2) / 2) fun i => g ((k + 3) / 2 + i)).1 j).depth ≤ E :=
        fun j => (q1 j).trans (by omega)
      have q2' : ∀ j, ((wal ((k + 2) / 2) fun i => g ((k + 3) / 2 + i)).2 j).depth ≤ E :=
        fun j => (q2 j).trans (by omega)
      have u1 := depth_csaS p1 p2 q1'
      have v1 := depth_csaT p1 p2 q1'
      have q2'' : ∀ j, ((wal ((k + 2) / 2) fun i => g ((k + 3) / 2 + i)).2 j).depth ≤ E + 3 :=
        fun j => (q2' j).trans (by omega)
      rw [wal]
      refine ⟨fun j => (depth_csaS u1 v1 q2'' j).trans (by omega),
        fun j => (depth_csaT u1 v1 q2'' j).trans (by omega)⟩

/-! ## Ripple-carry addition and comparison with a constant -/

/-- The carries of `s + t`. -/
def carry (s t : Num n) : ℕ → Formula n
  | 0 => ff
  | i + 1 => maj3 (s i) (t i) (carry s t i)

/-- The bits of `s + t`. -/
def rsum (s t : Num n) : Num n := fun i => xor3 (s i) (t i) (carry s t i)

theorem ripple_identity (x : Cube n) (s t : Num n) (W : ℕ) :
    val x W (rsum s t) + 2 ^ W * bv ((carry s t W).eval x) = val x W s + val x W t := by
  induction W with
  | zero => simp [val, carry, bv]
  | succ W ih =>
    simp only [val_succ]
    have h := bits3 x (s W) (t W) (carry s t W)
    have e : carry s t (W + 1) = maj3 (s W) (t W) (carry s t W) := rfl
    have e2 : rsum s t W = xor3 (s W) (t W) (carry s t W) := rfl
    rw [e, e2, pow_succ]
    zify at ih h ⊢
    linear_combination ih + 2 ^ W * h

theorem ripple_val (x : Cube n) (s t : Num n) (W : ℕ) (h : val x W s + val x W t < 2 ^ W) :
    val x W (rsum s t) = val x W s + val x W t := by
  have := ripple_identity x s t W
  have hb : bv ((carry s t W).eval x) = 0 := by
    rcases Nat.eq_zero_or_pos (bv ((carry s t W).eval x)) with h0 | h0
    · exact h0
    · exfalso; nlinarith
  rw [hb, mul_zero, add_zero] at this
  exact this

/-- Compares the low `j` bits of `r` with `T mod 2^j`. -/
def cmp (r : Num n) (T : ℕ) : ℕ → Formula n
  | 0 => tt
  | j + 1 => if T.testBit j then fAnd (r j) (cmp r T j) else fOr (r j) (cmp r T j)

theorem eval_cmp (x : Cube n) (r : Num n) (T : ℕ) (j : ℕ) :
    (cmp r T j).eval x = decide (T % 2 ^ j ≤ val x j r) := by
  induction j with
  | zero => simp [cmp, val, Nat.mod_one]
  | succ j ih =>
    have hv := val_lt x j r
    have hT : T % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
    rw [Nat.mod_pow_succ, val_succ]
    simp only [cmp, Nat.testBit_eq_decide_div_mod_eq]
    have hb : T / 2 ^ j % 2 = 0 ∨ T / 2 ^ j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hb with hb | hb <;> rw [hb] <;> cases hr : (r j).eval x <;>
      simp [bv, hr, ih] <;> omega

theorem depth_carry {s t : Num n} {D : ℕ} (hs : ∀ i, (s i).depth ≤ D)
    (ht : ∀ i, (t i).depth ≤ D) (i : ℕ) : (carry s t i).depth ≤ D + 3 * i := by
  induction i with
  | zero => simp [carry, ff, Formula.depth]
  | succ i ih =>
    exact (depth_maj3 ((hs i).trans (by omega)) ((ht i).trans (by omega)) ih).trans (by omega)

theorem depth_rsum {s t : Num n} {D : ℕ} (hs : ∀ i, (s i).depth ≤ D)
    (ht : ∀ i, (t i).depth ≤ D) (i : ℕ) : (rsum s t i).depth ≤ D + 3 * i + 2 :=
  depth_xor3 ((hs i).trans (by omega)) ((ht i).trans (by omega)) (depth_carry hs ht i)

theorem depth_cmp {s t : Num n} {D : ℕ} (hs : ∀ i, (s i).depth ≤ D)
    (ht : ∀ i, (t i).depth ≤ D) (T j : ℕ) : (cmp (rsum s t) T j).depth ≤ D + 4 * j := by
  induction j with
  | zero => simp [cmp, tt, Formula.depth]
  | succ j ih =>
    have hr := depth_rsum hs ht j
    simp only [cmp]
    split <;> simp only [fAnd, fOr, depth_gate] <;> omega

/-! ## Majority -/

/-- The input bits as one-bit numbers. -/
def inNum (k : ℕ) (f : Fin k → Formula n) (i : ℕ) : Num n := fun j =>
  if j = 0 then (if h : i < k then f ⟨i, h⟩ else ff) else ff

/-- The width of the numbers: `k < 2^W`. -/
def width (k : ℕ) : ℕ := Nat.clog 2 (k + 1) + 1

theorem lt_two_pow_width (k : ℕ) : k < 2 ^ width k := by
  have := Nat.le_pow_clog one_lt_two (k + 1)
  have h2 : 2 ^ Nat.clog 2 (k + 1) < 2 ^ width k := Nat.pow_lt_pow_right one_lt_two (by simp [width])
  omega

/-- **Majority of `k` formulas** (Kintali p. 25): the Wallace tree, a ripple-carry adder and a
comparison with `⌈k/2⌉`. -/
def majF (k : ℕ) (f : Fin k → Formula n) : Formula n :=
  cmp (rsum (wal k (inNum k f)).1 (wal k (inNum k f)).2) ((k + 1) / 2) (width k)

theorem val_inNum (x : Cube n) (k : ℕ) (f : Fin k → Formula n) (i : ℕ) (W : ℕ) (hW : 1 ≤ W) :
    val x W (inNum k f i) = if h : i < k then bv ((f ⟨i, h⟩).eval x) else 0 := by
  obtain ⟨W, rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
  induction W with
  | zero =>
    simp only [val, zero_add, range_one, sum_singleton, pow_zero, one_mul, inNum, if_pos]
    split <;> simp [ff, bv, Formula.eval]
  | succ W ih =>
    rw [val_succ, ih (by omega)]
    simp [inNum, ff, bv, Formula.eval]

theorem eval_majF (x : Cube n) (k : ℕ) (f : Fin k → Formula n) :
    (majF k f).eval x = decide ((k + 1) / 2 ≤ (univ.filter fun i => (f i).eval x = true).card) := by
  set W := width k
  have hW : 1 ≤ W := by simp [W, width]
  have hk : k < 2 ^ W := lt_two_pow_width k
  have hsum : ∑ i ∈ range k, val x W (inNum k f i) =
      (univ.filter fun i => (f i).eval x = true).card := by
    rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => val x W (inNum k f i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_inNum x k f i W hW, dif_pos i.2]
    simp only [Fin.eta, bv]
  have hcount : (univ.filter fun i => (f i).eval x = true).card ≤ k := by
    simpa using card_filter_le (univ : Finset (Fin k)) _
  have hw := val_wal x W k (inNum k f) (by rw [hsum]; omega)
  rw [hsum] at hw
  have hr := ripple_val x (wal k (inNum k f)).1 (wal k (inNum k f)).2 W (by omega)
  unfold majF
  rw [eval_cmp, hr, hw, Nat.mod_eq_of_lt (show (k + 1) / 2 < 2 ^ width k by
    have := lt_two_pow_width k; omega)]

theorem depth_majF (k : ℕ) (f : Fin k → Formula n) (D : ℕ) (hf : ∀ i, (f i).depth ≤ D) :
    (majF k f).depth ≤ D + 6 * Nat.clog 2 k + 4 * width k := by
  have hin : ∀ i < k, ∀ j, (inNum k f i j).depth ≤ D := by
    intro i hi j
    simp only [inNum]
    split
    · exact hf _
    · simp [ff, Formula.depth]
  obtain ⟨h1, h2⟩ := depth_wal D k (inNum k f) hin
  exact depth_cmp h1 h2 _ _

/-! ## Circuits over unbounded fan-in AND, OR and majority -/

/-- A `TC⁰`-type circuit, unfolded into a tree (unfolding does not change depth or fan-in):
literals, constants, negation, and unbounded fan-in AND, OR and majority. -/
inductive TC (n : ℕ) where
  | lit (i : Fin n) (neg : Bool)
  | const (b : Bool)
  | not (t : TC n)
  | and (k : ℕ) (f : Fin k → TC n)
  | or (k : ℕ) (f : Fin k → TC n)
  | maj (k : ℕ) (f : Fin k → TC n)

namespace TC

/-- A majority gate on `k` wires outputs one when at least `⌈k/2⌉` of them are one. -/
def eval : TC n → Cube n → Bool
  | lit i b, x => xor b (x i)
  | const b, _ => b
  | not t, x => !(t.eval x)
  | and _ f, x => decide (∀ i, (f i).eval x = true)
  | or _ f, x => decide (∃ i, (f i).eval x = true)
  | maj k f, x => decide ((k + 1) / 2 ≤ (univ.filter fun i => (f i).eval x = true).card)

def depth : TC n → ℕ
  | lit _ _ => 0
  | const _ => 0
  | not t => t.depth + 1
  | and _ f => (univ.sup fun i => (f i).depth) + 1
  | or _ f => (univ.sup fun i => (f i).depth) + 1
  | maj _ f => (univ.sup fun i => (f i).depth) + 1

def fanin : TC n → ℕ
  | lit _ _ => 0
  | const _ => 0
  | not t => t.fanin
  | and k f => max k (univ.sup fun i => (f i).fanin)
  | or k f => max k (univ.sup fun i => (f i).fanin)
  | maj k f => max k (univ.sup fun i => (f i).fanin)

end TC

/-- The depth of the formula per circuit level, for fan-in at most `F`. -/
def cost (F : ℕ) : ℕ := 6 * Nat.clog 2 F + 4 * width F + 1

theorem cost_mono {k F : ℕ} (h : k ≤ F) : Nat.clog 2 k ≤ cost F ∧
    6 * Nat.clog 2 k + 4 * width k ≤ cost F := by
  have h1 := Nat.clog_mono_right 2 h
  have h2 : width k ≤ width F := by
    simp only [width]; have := Nat.clog_mono_right 2 (show k + 1 ≤ F + 1 by omega); omega
  simp only [cost]; constructor <;> omega

/-- **`TC⁰ ⊆ NC¹`**: a circuit of depth `d` and fan-in at most `F` has an equivalent fan-in-two
formula of depth at most `d · cost F = d · O(log F)`. -/
theorem toFormula (F : ℕ) : ∀ t : TC n, t.fanin ≤ F →
    ∃ φ : Formula n, (∀ x, φ.eval x = t.eval x) ∧ φ.depth ≤ t.depth * cost F := by
  intro t
  induction t with
  | lit i b => exact fun _ => ⟨.lit i b, fun x => rfl, by simp [Formula.depth]⟩
  | const b => exact fun _ => ⟨.const b, fun x => rfl, by simp [Formula.depth]⟩
  | not t ih =>
    intro hF
    obtain ⟨φ, he, hd⟩ := ih hF
    refine ⟨fNot φ, fun x => by simp [he, TC.eval], ?_⟩
    simp only [fNot, depth_gate, TC.depth, max_self]
    have : 1 ≤ cost F := by simp [cost]
    nlinarith
  | and k f ih =>
    intro hF
    have hk : k ≤ F := le_trans (le_max_left _ _) hF
    have hch : ∀ i, (f i).fanin ≤ F := fun i =>
      le_trans (le_trans (le_sup (f := fun i => (f i).fanin) (mem_univ i)) (le_max_right _ _)) hF
    choose φ he hd using fun i => ih i (hch i)
    refine ⟨bal (fun a b => a && b) tt k φ, fun x => ?_, ?_⟩
    · simp only [TC.eval]
      by_cases h : ∀ i, (f i).eval x = true
      · rw [decide_eq_true h]
        exact (eval_bal_and k φ x).mpr fun i => by rw [he]; exact h i
      · rw [decide_eq_false h]
        cases hb : (bal (fun a b => a && b) tt k φ).eval x
        · rfl
        · exact absurd (fun i => by rw [← he]; exact (eval_bal_and k φ x).mp hb i) h
    · set S := univ.sup fun i => (f i).depth
      have hφ : ∀ i, (φ i).depth ≤ S * cost F := fun i =>
        (hd i).trans (Nat.mul_le_mul_right _ (le_sup (f := fun i => (f i).depth) (mem_univ i)))
      have := depth_bal (fun a b => a && b) tt rfl k φ _ hφ
      simp only [TC.depth]
      have := (cost_mono hk).1
      nlinarith
  | or k f ih =>
    intro hF
    have hk : k ≤ F := le_trans (le_max_left _ _) hF
    have hch : ∀ i, (f i).fanin ≤ F := fun i =>
      le_trans (le_trans (le_sup (f := fun i => (f i).fanin) (mem_univ i)) (le_max_right _ _)) hF
    choose φ he hd using fun i => ih i (hch i)
    refine ⟨bal (fun a b => a || b) ff k φ, fun x => ?_, ?_⟩
    · simp only [TC.eval]
      by_cases h : ∃ i, (f i).eval x = true
      · rw [decide_eq_true h]
        obtain ⟨i, hi⟩ := h
        exact (eval_bal_or k φ x).mpr ⟨i, by rw [he]; exact hi⟩
      · rw [decide_eq_false h]
        cases hb : (bal (fun a b => a || b) ff k φ).eval x
        · rfl
        · obtain ⟨i, hi⟩ := (eval_bal_or k φ x).mp hb
          exact absurd ⟨i, by rw [← he]; exact hi⟩ h
    · set S := univ.sup fun i => (f i).depth
      have hφ : ∀ i, (φ i).depth ≤ S * cost F := fun i =>
        (hd i).trans (Nat.mul_le_mul_right _ (le_sup (f := fun i => (f i).depth) (mem_univ i)))
      have := depth_bal (fun a b => a || b) ff rfl k φ _ hφ
      simp only [TC.depth]
      have := (cost_mono hk).1
      nlinarith
  | maj k f ih =>
    intro hF
    have hk : k ≤ F := le_trans (le_max_left _ _) hF
    have hch : ∀ i, (f i).fanin ≤ F := fun i =>
      le_trans (le_trans (le_sup (f := fun i => (f i).fanin) (mem_univ i)) (le_max_right _ _)) hF
    choose φ he hd using fun i => ih i (hch i)
    refine ⟨majF k φ, fun x => ?_, ?_⟩
    · rw [eval_majF]
      simp only [TC.eval, he]
    · set S := univ.sup fun i => (f i).depth
      have hφ : ∀ i, (φ i).depth ≤ S * cost F := fun i =>
        (hd i).trans (Nat.mul_le_mul_right _ (le_sup (f := fun i => (f i).depth) (mem_univ i)))
      have := depth_majF k φ _ hφ
      simp only [TC.depth]
      have := (cost_mono hk).2
      nlinarith

end KBridge.TC0
