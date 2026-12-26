/-
  A polynomially faithful input encoding for SAT, replacing `cnfOfNat` (2026-12-25).

  Why: `BDHCore.cnfOfNat N = Denumerable.ofNat (List (List ℕ)) N` codes the tail of a list by
  `Nat.unpair`'s second component (about √N), so every extra clause doubles the bit length of the
  code.  An input of length `n` then carries only `O(log n)` clauses, and SAT on such inputs is
  polynomial (dynamic programming over sets of satisfied clauses).  So with `cnfOfNat`,
  `∃m ∀N ¬ErrSAT m N` holds for a trivial reason and `ErrSAT` does not express P ≠ NP.
  (`calc/encoding_check.py` prints the bit lengths; `cnfOfNat_length_le` below proves the clause
  bound in Lean.)

  The fix keeps the machine model, the input tape (binary of `N`, least significant bit first)
  and the clock `|N|^k + k` of `BDHCore` unchanged.  Only the meaning of the input changes: the
  tape is read as 2-bit tokens `0`, `1` (binary digits, most significant first), `2` (end of a
  literal) and `3` (end of a clause).  Every CNF `x` has a code `encode2 x` whose length is
  linear in the written size of `x` (`size_encode2`, `length_cnfTokens`), and decoding it gives a
  CNF with the same clauses and literals (`cnf2_encode2`, `satisfiable_cnf2_encode2`).
-/
import BDHCore
import Mathlib.Data.Nat.Digits.Defs

namespace PNPProvability
open Encodable Denumerable

/-! ## Tokens and the decoder -/

/-- The 2-bit tokens of `N`: token `i` is `N / 4^i % 4` (bits `2i`, `2i+1`), for
`i < |N| / 2`; an odd last bit is ignored. -/
def tokens (N : ℕ) : List ℕ := (List.range (Nat.size N / 2)).map fun i ↦ N / 4 ^ i % 4

/-- Decoder state: the literal being read, the clause being read, the clauses read so far. -/
abbrev DState := ℕ × List ℕ × List (List ℕ)

/-- One token: `0`/`1` append a binary digit, `2` ends a literal, `3` ends a clause. -/
def dstep (s : DState) (t : ℕ) : DState :=
  cond (t == 0) (2 * s.1, s.2.1, s.2.2)
    (cond (t == 1) (2 * s.1 + 1, s.2.1, s.2.2)
      (cond (t == 2) (0, s.1 :: s.2.1, s.2.2) (0, [], s.2.1 :: s.2.2)))

/-- The CNF read from a token list (a pending unfinished clause is dropped). -/
def cnfOfTokens (ts : List ℕ) : CNF := (ts.foldl dstep (0, [], [])).2.2

/-- The CNF instance coded by `N` in the new encoding. -/
def cnf2 (N : ℕ) : CNF := cnfOfTokens (tokens N)

/-! ## Primitive recursiveness -/

lemma primrec_tokens : Primrec tokens := by
  unfold tokens
  refine Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_div.comp primrec_size (Primrec.const 2))) ?_
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (primrec_pow.comp (Primrec.const 4) Primrec.snd)) (Primrec.const 4)

lemma primrec_dstep : Primrec₂ dstep := by
  unfold dstep
  have ht : Primrec fun p : DState × ℕ ↦ p.2 := Primrec.snd
  have hc : Primrec fun p : DState × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hC : Primrec fun p : DState × ℕ ↦ p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hX : Primrec fun p : DState × ℕ ↦ p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have h2c : Primrec fun p : DState × ℕ ↦ 2 * p.1.1 := Primrec.nat_mul.comp (Primrec.const 2) hc
  refine Primrec.cond (Primrec.beq.comp ht (Primrec.const 0))
    (Primrec.pair h2c (Primrec.pair hC hX)) ?_
  refine Primrec.cond (Primrec.beq.comp ht (Primrec.const 1))
    (Primrec.pair (Primrec.succ.comp h2c) (Primrec.pair hC hX)) ?_
  exact Primrec.cond (Primrec.beq.comp ht (Primrec.const 2))
    (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.list_cons.comp hc hC) hX))
    (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const []) (Primrec.list_cons.comp hC hX)))

lemma primrec_cnfOfTokens : Primrec cnfOfTokens := by
  unfold cnfOfTokens
  have := Primrec.list_foldl (f := fun ts : List ℕ ↦ ts) (g := fun _ ↦ ((0, [], []) : DState))
    (h := fun _ p ↦ dstep p.1 p.2) Primrec.id (Primrec.const _)
    (primrec_dstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.snd.comp (Primrec.snd.comp this)

lemma primrec_cnf2 : Primrec cnf2 := primrec_cnfOfTokens.comp primrec_tokens

lemma primrecPred_satBits2 : PrimrecPred fun N : ℕ ↦ SatBits (cnf2 N) := by
  have hcl : PrimrecRel fun (C : List ℕ) (a : ℕ) ↦ ∃ l ∈ C, LitTrue (fun v ↦ a.testBit v) l :=
    primrecRel_litTrue.exists_mem_list
  have hx : PrimrecRel fun (x : CNF) (a : ℕ) ↦
      ∀ C ∈ x, ∃ l ∈ C, LitTrue (fun v ↦ a.testBit v) l :=
    hcl.forall_mem_list
  have hR : PrimrecRel fun (a N : ℕ) ↦
      ∀ C ∈ cnf2 N, ∃ l ∈ C, LitTrue (fun v ↦ a.testBit v) l :=
    hx.comp (primrec_cnf2.comp Primrec.snd) Primrec.fst
  have hE := hR.exists_lt
  exact (hE.comp (primrec_pow.comp (Primrec.const 2) (primrec_varBound.comp primrec_cnf2))
    Primrec.id).of_eq fun N ↦ Iff.rfl

/-! ## The corrected error relation -/

open scoped Classical in
/-- `ErrSAT2 m N`: the clocked machine `m = ⟪c, k⟫` (same model and clock as `ErrSAT`) does not
halt within `|N|^k + k` steps with the correct SAT answer for the CNF `cnf2 N`. -/
noncomputable def ErrSAT2 (m N : ℕ) : Prop :=
  clockedRun m N ≠ some (if Satisfiable (cnf2 N) then 1 else 0)

lemma errSAT2_iff (m N : ℕ) :
    ErrSAT2 m N ↔ clockedRun m N ≠ some (if SatBits (cnf2 N) then 1 else 0) := by
  unfold ErrSAT2
  have := satisfiable_iff_satBits (cnf2 N)
  by_cases h : SatBits (cnf2 N)
  · simp [h, this.mpr h]
  · simp [h, mt this.mp h]

theorem errSAT2_primrec : PrimrecPred fun p : ℕ × ℕ ↦ ErrSAT2 p.1 p.2 := by
  have hrhs : Primrec fun p : ℕ × ℕ ↦
      (some (if SatBits (cnf2 p.2) then 1 else 0) : Option ℕ) :=
    Primrec.option_some.comp
      (Primrec.ite (primrecPred_satBits2.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))
  exact (Primrec.eq.comp primrec_clockedRun hrhs).not.of_eq fun p ↦ (errSAT2_iff p.1 p.2).symm

/-- Sanity: the empty-table machine is correct on every unsatisfiable instance. -/
lemma not_errSAT2_nil_of_unsat (k N : ℕ) (h : ¬ Satisfiable (cnf2 N)) :
    ¬ ErrSAT2 (Nat.pair (encode ([] : TM.Table)) k) N := by
  unfold ErrSAT2 clockedRun
  simp [h, TM.run_nil]

/-- Sanity: `ErrSAT2` is not identically false: the empty-table machine (output `0`) errs on
input `0`, which codes the empty CNF (satisfiable). -/
lemma errSAT2_nil_zero (k : ℕ) : ErrSAT2 (Nat.pair (encode ([] : TM.Table)) k) 0 := by
  have hsat : Satisfiable (cnf2 0) := ⟨fun _ ↦ false, by simp [cnf2, tokens, cnfOfTokens]⟩
  unfold ErrSAT2 clockedRun
  simp [hsat, TM.run_nil]

/-! ## Faithfulness of the new encoding

Every CNF `x` has a code `encode2 x` of bit length `2 · (written size of x)`, where the written
size counts the binary digits of each literal plus one separator per literal and per clause; and
decoding returns the same clauses and literals (up to order). -/

/-- Tokens of a literal: its binary digits, most significant first, then `2`. -/
def litTokens (l : ℕ) : List ℕ := (Nat.digits 2 l).reverse ++ [2]

/-- Tokens of a clause: its literals, then `3`. -/
def clauseTokens (C : List ℕ) : List ℕ := C.flatMap litTokens ++ [3]

/-- Tokens of a CNF. -/
def cnfTokens (x : CNF) : List ℕ := x.flatMap clauseTokens

/-- The number whose 2-bit tokens are `ts` (first token = lowest bits). -/
def ofTokens : List ℕ → ℕ
  | [] => 0
  | t :: ts => t + 4 * ofTokens ts

/-- The code of a CNF in the new encoding. -/
def encode2 (x : CNF) : ℕ := ofTokens (cnfTokens x)

lemma foldl_dstep_digits (L : List ℕ) (c : ℕ) (cl : List ℕ) (acc : List (List ℕ))
    (hL : ∀ d ∈ L, d < 2) :
    L.foldl dstep (c, cl, acc) = (L.foldl (fun c d ↦ 2 * c + d) c, cl, acc) := by
  induction L generalizing c with
  | nil => rfl
  | cons d L ih =>
    have hd : d < 2 := hL d (by simp)
    have hstep : dstep (c, cl, acc) d = (2 * c + d, cl, acc) := by
      obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · simp [dstep]
      · simp [dstep]
    simp only [List.foldl_cons, hstep]
    exact ih _ fun d' hd' ↦ hL d' (by simp [hd'])

lemma foldl_two_reverse (L : List ℕ) :
    L.reverse.foldl (fun c d ↦ 2 * c + d) 0 = Nat.ofDigits 2 L := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    rw [List.reverse_cons, List.foldl_append, ih, Nat.ofDigits_cons]
    simp only [List.foldl_cons, List.foldl_nil]
    omega

lemma foldl_litTokens (l : ℕ) (cl : List ℕ) (acc : List (List ℕ)) :
    (litTokens l).foldl dstep (0, cl, acc) = (0, l :: cl, acc) := by
  unfold litTokens
  rw [List.foldl_append, foldl_dstep_digits _ _ _ _
    (fun d hd ↦ Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)),
    foldl_two_reverse, Nat.ofDigits_digits]
  simp [dstep]

lemma foldl_lits (C : List ℕ) (cl : List ℕ) (acc : List (List ℕ)) :
    (C.flatMap litTokens).foldl dstep (0, cl, acc) = (0, C.reverse ++ cl, acc) := by
  induction C generalizing cl with
  | nil => simp
  | cons l C ih => simp [List.flatMap_cons, List.foldl_append, foldl_litTokens, ih]

lemma foldl_clauseTokens (C : List ℕ) (acc : List (List ℕ)) :
    (clauseTokens C).foldl dstep (0, [], acc) = (0, [], C.reverse :: acc) := by
  simp [clauseTokens, List.foldl_append, foldl_lits, dstep]

lemma foldl_cnfTokens (x : CNF) (acc : List (List ℕ)) :
    (x.flatMap clauseTokens).foldl dstep (0, [], acc) =
      (0, [], (x.map List.reverse).reverse ++ acc) := by
  induction x generalizing acc with
  | nil => simp
  | cons C x ih => simp [List.flatMap_cons, List.foldl_append, foldl_clauseTokens, ih]

lemma cnfOfTokens_cnfTokens (x : CNF) :
    cnfOfTokens (cnfTokens x) = (x.map List.reverse).reverse := by
  simp [cnfOfTokens, cnfTokens, foldl_cnfTokens]

lemma cnfTokens_lt_four (x : CNF) : ∀ t ∈ cnfTokens x, t < 4 := by
  intro t ht
  simp only [cnfTokens, clauseTokens, litTokens, List.mem_flatMap, List.mem_append,
    List.mem_singleton] at ht
  obtain ⟨C, -, (⟨l, -, (hd | rfl)⟩ | rfl)⟩ := ht
  · have := Nat.digits_lt_base (b := 2) (by norm_num) (List.mem_reverse.mp hd); omega
  · omega
  · omega

lemma ofTokens_lt (ts : List ℕ) (h : ∀ t ∈ ts, t < 4) : ofTokens ts < 4 ^ ts.length := by
  induction ts with
  | nil => simp [ofTokens]
  | cons t ts ih =>
    have ht := h t (by simp)
    have := ih fun t' ht' ↦ h t' (by simp [ht'])
    simp only [ofTokens, List.length_cons, pow_succ]
    omega

lemma ofTokens_ge (ts : List ℕ) (u : ℕ) (hu : 2 ≤ u) :
    2 * 4 ^ ts.length ≤ ofTokens (ts ++ [u]) := by
  induction ts with
  | nil => simp [ofTokens]; omega
  | cons t ts ih =>
    simp only [List.cons_append, ofTokens, List.length_cons, pow_succ]
    omega

lemma ofTokens_div_mod (ts : List ℕ) (h : ∀ t ∈ ts, t < 4) (i : ℕ) :
    ofTokens ts / 4 ^ i % 4 = ts.getD i 0 := by
  induction ts generalizing i with
  | nil => simp [ofTokens]
  | cons t ts ih =>
    have ht := h t (by simp)
    cases i with
    | zero => simp [ofTokens]; omega
    | succ i =>
      have h4 : (t + 4 * ofTokens ts) / 4 = ofTokens ts := by omega
      rw [ofTokens, pow_succ, mul_comm (4 ^ i) 4, ← Nat.div_div_eq_div_mul, h4,
        ih (fun t' ht' ↦ h t' (by simp [ht'])) i]
      simp

lemma size_ofTokens (ts : List ℕ) (u : ℕ) (hu : 2 ≤ u) (h : ∀ t ∈ ts ++ [u], t < 4) :
    Nat.size (ofTokens (ts ++ [u])) = 2 * (ts ++ [u]).length := by
  apply le_antisymm
  · apply Nat.size_le.mpr
    have := ofTokens_lt _ h
    rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  · have hge := ofTokens_ge ts u hu
    have : 2 * ts.length + 1 < Nat.size (ofTokens (ts ++ [u])) := by
      apply Nat.lt_size.mpr
      rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega
    simp only [List.length_append, List.length_singleton]
    omega

lemma tokens_ofTokens (ts : List ℕ) (u : ℕ) (hu : 2 ≤ u) (h : ∀ t ∈ ts ++ [u], t < 4) :
    tokens (ofTokens (ts ++ [u])) = ts ++ [u] := by
  unfold tokens
  rw [size_ofTokens ts u hu h, Nat.mul_div_cancel_left _ (by norm_num)]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [ofTokens_div_mod _ h i, List.getD_eq_getElem _ _ h2]

/-- **Round trip**: decoding the code of `x` gives `x` with clauses and literals reversed. -/
theorem cnf2_encode2 (x : CNF) : cnf2 (encode2 x) = (x.map List.reverse).reverse := by
  rcases List.eq_nil_or_concat x with rfl | ⟨L, C, rfl⟩
  · rfl
  · rw [List.concat_eq_append]
    have hct : cnfTokens (L ++ [C]) = (cnfTokens L ++ C.flatMap litTokens) ++ [3] := by
      simp [cnfTokens, clauseTokens, List.flatMap_append]
    have h4 := cnfTokens_lt_four (L ++ [C])
    rw [hct] at h4
    unfold cnf2 encode2
    rw [hct, tokens_ofTokens _ 3 (by norm_num) h4, ← hct, cnfOfTokens_cnfTokens]

lemma satisfiable_reverse_reverse (x : CNF) :
    Satisfiable ((x.map List.reverse).reverse) ↔ Satisfiable x := by
  unfold Satisfiable
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun C hC ↦ ?_⟩
    obtain ⟨l, hl, hσ⟩ := h C.reverse (List.mem_reverse.mpr (List.mem_map.mpr ⟨C, hC, rfl⟩))
    exact ⟨l, List.mem_reverse.mp hl, hσ⟩
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun C hC ↦ ?_⟩
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hC)
    obtain ⟨l, hl, hσ⟩ := h D hD
    exact ⟨l, List.mem_reverse.mpr hl, hσ⟩

/-- Decoding the code of `x` gives an instance with the same satisfiability. -/
theorem satisfiable_cnf2_encode2 (x : CNF) : Satisfiable (cnf2 (encode2 x)) ↔ Satisfiable x := by
  rw [cnf2_encode2, satisfiable_reverse_reverse]

/-- The code of `x` has bit length exactly twice the number of tokens. -/
theorem size_encode2 (x : CNF) : Nat.size (encode2 x) = 2 * (cnfTokens x).length := by
  rcases List.eq_nil_or_concat x with rfl | ⟨L, C, rfl⟩
  · rfl
  · rw [List.concat_eq_append]
    have hct : cnfTokens (L ++ [C]) = (cnfTokens L ++ C.flatMap litTokens) ++ [3] := by
      simp [cnfTokens, clauseTokens, List.flatMap_append]
    have h4 := cnfTokens_lt_four (L ++ [C])
    rw [hct] at h4
    unfold encode2
    rw [hct, size_ofTokens _ 3 (by norm_num) h4]

/-- The number of tokens is the written size: binary digits of each literal, one separator per
literal and one per clause. -/
theorem length_cnfTokens (x : CNF) :
    (cnfTokens x).length =
      (x.map fun C ↦ (C.map fun l ↦ (Nat.digits 2 l).length + 1).sum + 1).sum := by
  simp [cnfTokens, clauseTokens, litTokens, List.length_flatMap]

/-! ## The old encoding: an input of length `n` has at most `log₂ (n + 1) + 2` clauses -/

lemma unpair_snd_mul_le (v : ℕ) : (Nat.unpair v).2 * (Nat.unpair v).2 ≤ v := by
  have hs := Nat.sqrt_le v
  have hlt := Nat.lt_succ_sqrt v
  dsimp only [Nat.unpair]
  split_ifs with h
  · exact hs
  · simp only
    have h1 : v - Nat.sqrt v * Nat.sqrt v - Nat.sqrt v ≤ Nat.sqrt v := by
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hlt
      omega
    exact (Nat.mul_le_mul h1 h1).trans hs

lemma two_size_le_of_sq_lt {u N : ℕ} (hu : 0 < u) (h : u * u < N) :
    2 * Nat.size u ≤ Nat.size N + 1 := by
  have hsu := Nat.size_pos.mpr hu
  have h1 : 2 ^ (Nat.size u - 1) ≤ u := Nat.lt_size.mp (by omega)
  have h2 : 2 ^ (Nat.size u - 1 + (Nat.size u - 1)) ≤ u * u := by
    rw [pow_add]; exact Nat.mul_le_mul h1 h1
  have h3 : Nat.size u - 1 + (Nat.size u - 1) < Nat.size N := Nat.lt_size.mpr (by omega)
  omega

lemma list_length_bound_aux {α : Type*} [Denumerable α] (N : ℕ) :
    2 ≤ (ofNat (List α) N).length →
      2 ^ (ofNat (List α) N).length ≤ 4 * (Nat.size N - 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    cases N with
    | zero => simp [Denumerable.list_ofNat_zero] at hN
    | succ v =>
      rw [Denumerable.list_ofNat_succ] at hN ⊢
      simp only [List.length_cons] at hN ⊢
      have hu2 := unpair_snd_mul_le v
      have hupos : 0 < (Nat.unpair v).2 := by
        rcases Nat.eq_zero_or_pos (Nat.unpair v).2 with h0 | h0
        · rw [h0, Denumerable.list_ofNat_zero] at hN; simp at hN
        · exact h0
      have hsz := two_size_le_of_sq_lt hupos (show _ < v + 1 by omega)
      have hult : (Nat.unpair v).2 < v + 1 := by
        have : (Nat.unpair v).2 ≤ (Nat.unpair v).2 * (Nat.unpair v).2 :=
          Nat.le_mul_of_pos_left _ hupos
        omega
      have hsu := Nat.size_pos.mpr hupos
      by_cases hL : 2 ≤ (ofNat (List α) (Nat.unpair v).2).length
      · have := ih _ hult hL
        rw [pow_succ]
        omega
      · have hL1 : (ofNat (List α) (Nat.unpair v).2).length = 1 := by omega
        rw [hL1]
        have : 2 ≤ Nat.size (v + 1) := by
          have : 2 ≤ v + 1 := by
            have : 1 ≤ (Nat.unpair v).2 * (Nat.unpair v).2 := Nat.one_le_iff_ne_zero.mpr
              (Nat.mul_ne_zero (by omega) (by omega))
            omega
          exact Nat.lt_size.mpr (by simpa using this)
        omega

/-- Mathlib's `Denumerable` code of a list: a code of bit length `n` has at most
`log₂ (n + 1) + 2` entries (`2 ^ length ≤ 4 n + 4`). -/
theorem list_length_bound {α : Type*} [Denumerable α] (N : ℕ) :
    2 ^ (ofNat (List α) N).length ≤ 4 * Nat.size N + 4 := by
  by_cases h : 2 ≤ (ofNat (List α) N).length
  · have := list_length_bound_aux N h; omega
  · have h' : (ofNat (List α) N).length = 0 ∨ (ofNat (List α) N).length = 1 := by omega
    rcases h' with h' | h' <;> rw [h'] <;> omega

/-- **The old encoding is too compressive**: the CNF `cnfOfNat N` read by `ErrSAT` has at most
`log₂ (|N| + 1) + 2` clauses, where `|N| = Nat.size N` is the input length. -/
theorem cnfOfNat_length_le (N : ℕ) : 2 ^ (cnfOfNat N).length ≤ 4 * Nat.size N + 4 :=
  list_length_bound (α := List ℕ) N

end PNPProvability
