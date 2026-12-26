/-
  BDHCore: Step 2 of an earlier single-file version of this development (the machine model,
  the clocked run and the first, degenerate, input encoding `cnfOfNat`), kept unchanged so that
  it can be built without `GoodsteinPA.WainerGeneral`.  Steps 1 and 3 are in `BDHWainer.lean`.
-/
import Foundation.FirstOrder.Arithmetic.R0.Representation
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.Data.Nat.Size

namespace PNPProvability
open FFL FFL.FirstOrder

/-! ## Step 2: the error relation for clocked SAT solvers

  `m` codes a pair (code c, exponent k); `N` codes a CNF instance x.
  `ErrSAT m N :↔ TM.run c (|N|^k + k) (tape of N) ≠ some (if Satisfiable x then 1 else 0)`,
  where `TM.run` runs a single-tape Turing machine for at most the given number of steps. -/

section Step2
open Nat.Partrec Encodable Denumerable
open Nat.Partrec Encodable Denumerable

/-! ### CNF instances and satisfiability -/

/-- CNF instances: a list of clauses, each a list of literals.  Literal `l` mentions
variable `l / 2` and is negated iff `l % 2 = 1` (DIMACS-style polarity bit). -/
abbrev CNF := List (List ℕ)

/-- Literal `l` is true under the assignment `σ`. -/
def LitTrue (σ : ℕ → Bool) (l : ℕ) : Prop := σ (l / 2) = decide (l % 2 = 0)

/-- `x` is satisfiable: some assignment makes some literal of every clause true. -/
def Satisfiable (x : CNF) : Prop := ∃ σ : ℕ → Bool, ∀ C ∈ x, ∃ l ∈ C, LitTrue σ l

/-- The instance coded by `N` (every natural number codes an instance). -/
def cnfOfNat (N : ℕ) : CNF := ofNat CNF N

/-- A strict upper bound for the variables occurring in `x`. -/
def varBound (x : CNF) : ℕ := x.foldr (fun C s => C.foldr (· + ·) s) 0 + 1

lemma le_foldr_add (C : List ℕ) (s : ℕ) : s ≤ C.foldr (· + ·) s := by
  induction C with
  | nil => simp
  | cons a C ih => simp only [List.foldr_cons]; omega

lemma mem_le_foldr_add {C : List ℕ} {l : ℕ} (h : l ∈ C) (s : ℕ) : l ≤ C.foldr (· + ·) s := by
  induction C with
  | nil => simp at h
  | cons a C ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

lemma lit_lt_varBound {x : CNF} {C : List ℕ} {l : ℕ} (hC : C ∈ x) (hl : l ∈ C) :
    l / 2 < varBound x := by
  suffices l ≤ x.foldr (fun C s => C.foldr (· + ·) s) 0 by
    unfold varBound; have := Nat.div_le_self l 2; omega
  induction x with
  | nil => simp at hC
  | cons D x ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hC with rfl | hC
    · exact mem_le_foldr_add hl _
    · exact (ih hC).trans (le_foldr_add _ _)

/-- Every assignment agrees below `B` with the bits of some `a < 2 ^ B`. -/
lemma exists_bits (σ : ℕ → Bool) (B : ℕ) : ∃ a < 2 ^ B, ∀ v < B, a.testBit v = σ v := by
  induction B with
  | zero => exact ⟨0, by simp, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  | succ B ih =>
    obtain ⟨a, ha, hbits⟩ := ih
    cases hσ : σ B
    · refine ⟨a, ha.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)), ?_⟩
      intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
      · exact hbits v hv
      · rw [hσ]; exact Nat.testBit_lt_two_pow ha
    · refine ⟨2 ^ B + a, by rw [Nat.pow_succ]; omega, ?_⟩
      intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
      · rw [Nat.testBit_two_pow_add_gt hv]; exact hbits v hv
      · rw [hσ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]; rfl

/-- Bounded (decidable) form of satisfiability: search assignments coded by `a < 2 ^ varBound x`. -/
def SatBits (x : CNF) : Prop :=
  ∃ a < 2 ^ varBound x, ∀ C ∈ x, ∃ l ∈ C, LitTrue (fun v => a.testBit v) l

lemma satisfiable_iff_satBits (x : CNF) : Satisfiable x ↔ SatBits x := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨a, ha, hbits⟩ := exists_bits σ (varBound x)
    refine ⟨a, ha, fun C hC => ?_⟩
    obtain ⟨l, hl, hlt⟩ := hσ C hC
    refine ⟨l, hl, ?_⟩
    unfold LitTrue at hlt ⊢
    simp only; rw [hbits _ (lit_lt_varBound hC hl)]; exact hlt
  · rintro ⟨a, -, ha⟩
    exact ⟨fun v => a.testBit v, ha⟩

/-! ### Primitive recursiveness -/

lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have : Primrec fun p : ℕ × ℕ =>
      p.2.rec (motive := fun _ => ℕ) 1 fun n IH => (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 * p.1) p (n, IH) :=
    Primrec.nat_rec' Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  refine this.of_eq fun p => ?_
  obtain ⟨a, b⟩ := p
  simp only
  induction b with
  | zero => simp
  | succ b ih => simp [ih, pow_succ]

lemma size_eq_length_filter (N : ℕ) :
    Nat.size N = ((List.range (N + 1)).filter (fun s => decide (2 ^ s ≤ N))).length := by
  have hle : Nat.size N ≤ N + 1 :=
    Nat.size_le.mpr ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)))
  obtain ⟨t, ht⟩ : ∃ t, N + 1 = Nat.size N + t := ⟨N + 1 - Nat.size N, by omega⟩
  rw [ht, List.range_add, List.filter_append, List.length_append]
  rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · intro s hs
    simp only [List.mem_map, List.mem_range] at hs
    obtain ⟨u, -, rfl⟩ := hs
    simp only [decide_eq_true_eq, not_le]
    exact Nat.size_le.mp (Nat.le_add_right _ _) |>.trans_le (Nat.pow_le_pow_right Nat.two_pos le_rfl)
  · intro s hs
    simpa using Nat.lt_size.mp (List.mem_range.mp hs)

lemma primrec_size : Primrec Nat.size := by
  have hR : PrimrecRel fun (s N : ℕ) => 2 ^ s ≤ N :=
    Primrec.nat_le.comp (primrec_pow.comp (Primrec.const 2) Primrec.fst) Primrec.snd
  have := Primrec.list_length.comp
    ((PrimrecRel.listFilter hR).comp (Primrec.list_range.comp Primrec.succ) Primrec.id)
  exact this.of_eq fun N => (size_eq_length_filter N).symm

instance (σ : ℕ → Bool) (l : ℕ) : Decidable (LitTrue σ l) :=
  inferInstanceAs (Decidable (_ = _))

instance : DecidablePred SatBits := fun _ => inferInstanceAs (Decidable (∃ _ < _, _))

lemma primrec_varBound : Primrec varBound := by
  have hin : Primrec fun p : List ℕ × ℕ => p.1.foldr (· + ·) p.2 :=
    Primrec.list_foldr Primrec.fst Primrec.snd
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hout : Primrec fun x : CNF => x.foldr (fun C s => (C, s).1.foldr (· + ·) (C, s).2) 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) (hin.comp Primrec.snd).to₂
  exact (Primrec.succ.comp hout).of_eq fun x => rfl

lemma primrecRel_litTrue : PrimrecRel fun (l a : ℕ) => LitTrue (fun v => a.testBit v) l := by
  have hbit : Primrec fun p : ℕ × ℕ => decide (p.2 / 2 ^ (p.1 / 2) % 2 = 1) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.snd
      (primrec_pow.comp (Primrec.const 2) (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))))
        (Primrec.const 2)) (Primrec.const 1)).decide
  have hpol : Primrec fun p : ℕ × ℕ => decide (p.1 % 2 = 0) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)).decide
  exact (Primrec.eq.comp hbit hpol).of_eq fun p => by
    simp only [LitTrue, Nat.testBit_eq_decide_div_mod_eq]

lemma primrecPred_satBits : PrimrecPred fun N : ℕ => SatBits (cnfOfNat N) := by
  have hcl : PrimrecRel fun (C : List ℕ) (a : ℕ) => ∃ l ∈ C, LitTrue (fun v => a.testBit v) l :=
    primrecRel_litTrue.exists_mem_list
  have hx : PrimrecRel fun (x : CNF) (a : ℕ) =>
      ∀ C ∈ x, ∃ l ∈ C, LitTrue (fun v => a.testBit v) l :=
    hcl.forall_mem_list
  have hR : PrimrecRel fun (a N : ℕ) =>
      ∀ C ∈ cnfOfNat N, ∃ l ∈ C, LitTrue (fun v => a.testBit v) l :=
    hx.comp ((Primrec.ofNat CNF).comp Primrec.snd) Primrec.fst
  have hE := hR.exists_lt
  exact (hE.comp (primrec_pow.comp (Primrec.const 2) (primrec_varBound.comp (Primrec.ofNat CNF)))
    Primrec.id).of_eq fun N => Iff.rfl

/-! ### The machine model: single-tape Turing machines with a step clock -/

namespace TM

/-! A single-tape Turing machine model with explicit step counting.
  * Tape symbols are natural numbers; `0` is the blank.
  * A rule `(q, a, q', b, d)` reads: in state `q` scanning `a`, write `b`, go to state `q'`,
    move left if `d = 0` and right otherwise.  The first matching rule in the table is used.
  * The machine halts when no rule matches; its output is the halting state.
  * A configuration `(q, L, R)`: state `q`, the tape left of the head (nearest cell first),
    and the tape from the head rightwards (`R.headI` is the scanned symbol). -/

abbrev Rule := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Table := List Rule
abbrev Cfg := ℕ × List ℕ × List ℕ

/-- The action `(q', b, d)` of the first rule matching state `q` and symbol `a`, if any. -/
def lookup (tbl : Table) (q a : ℕ) : Option (ℕ × ℕ × ℕ) :=
  tbl.foldr (fun r acc => cond (r.1 == q && r.2.1 == a) (some r.2.2) acc) none

/-- Perform the action `(q', b, d)` on configuration `c`. -/
def act (c : Cfg) (r : ℕ × ℕ × ℕ) : Cfg :=
  cond (r.2.2 == 0)
    (r.1, c.2.1.tail, c.2.1.headI :: r.2.1 :: c.2.2.tail)
    (r.1, r.2.1 :: c.2.1, c.2.2.tail)

/-- One step; `none` if the machine has halted. -/
def step (tbl : Table) (c : Cfg) : Option Cfg :=
  (lookup tbl c.1 c.2.2.headI).map (act c)

/-- One step, staying put on a halted configuration. -/
def stepD (tbl : Table) (c : Cfg) : Cfg := (step tbl c).getD c

/-- Run for at most `t` steps from state `0` on tape `input`: the output (halting state) if the
machine has halted within `t` steps, `none` otherwise. -/
def run (tbl : Table) (t : ℕ) (input : List ℕ) : Option ℕ :=
  let c := (stepD tbl)^[t] (0, [], input)
  Option.casesOn (step tbl c) (some c.1) fun _ => none

/-- Binary input tape of `N`, least significant bit first, bit `0 ↦ 1`, bit `1 ↦ 2`;
its length is `Nat.size N`. -/
def inputTape (N : ℕ) : List ℕ :=
  (List.range (Nat.size N)).map fun i => cond (N / 2 ^ i % 2 == 1) 2 1

lemma inputTape_length (N : ℕ) : (inputTape N).length = Nat.size N := by simp [inputTape]

/-! ### Primitive recursiveness -/

lemma primrec_lookup : Primrec fun p : Table × ℕ × ℕ => lookup p.1 p.2.1 p.2.2 := by
  unfold lookup
  have hh : Primrec₂ fun (p : Table × ℕ × ℕ) (s : Rule × Option (ℕ × ℕ × ℕ)) =>
      cond (s.1.1 == p.2.1 && s.1.2.1 == p.2.2) (some s.1.2.2) s.2 := by
    refine Primrec.cond ?_ (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd)
    exact Primrec.and.comp
      (Primrec.beq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.beq.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec.list_foldr Primrec.fst (Primrec.const none) hh

lemma primrec_act : Primrec₂ act := by
  unfold act
  have hq : Primrec fun p : Cfg × (ℕ × ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun p : Cfg × (ℕ × ℕ × ℕ) => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec fun p : Cfg × (ℕ × ℕ × ℕ) => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec fun p : Cfg × (ℕ × ℕ × ℕ) => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec fun p : Cfg × (ℕ × ℕ × ℕ) => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.cond (Primrec.beq.comp hd (Primrec.const 0))
    (Primrec.pair hq (Primrec.pair (Primrec.list_tail.comp hL)
      (Primrec.list_cons.comp (Primrec.list_headI.comp hL)
        (Primrec.list_cons.comp hb (Primrec.list_tail.comp hR)))))
    (Primrec.pair hq (Primrec.pair (Primrec.list_cons.comp hb hL) (Primrec.list_tail.comp hR)))

lemma primrec_step : Primrec₂ step := by
  unfold step
  have hlk : Primrec fun p : Table × Cfg => lookup p.1 p.2.1 p.2.2.2.headI :=
    primrec_lookup.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.list_headI.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.option_map hlk (primrec_act.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_stepD : Primrec₂ stepD :=
  Primrec.option_getD.comp primrec_step Primrec.snd

lemma primrec_run : Primrec fun p : Table × ℕ × List ℕ => run p.1 p.2.1 p.2.2 := by
  unfold run
  have hit : Primrec fun p : Table × ℕ × List ℕ => (stepD p.1)^[p.2.1] (0, [], p.2.2) :=
    Primrec.nat_iterate (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const []) (Primrec.snd.comp Primrec.snd)))
      (primrec_stepD.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_casesOn (primrec_step.comp Primrec.fst hit)
    (Primrec.option_some.comp (Primrec.fst.comp hit)) (Primrec.const none)

end TM

/-! ### The error relation of clocked SAT solvers -/

/-- Run of the Turing machine coded by `m = ⟪c, k⟫` (transition table `ofNat TM.Table c`) on the
binary tape of `N`, for at most `|N|^k + k` steps (`|N| = Nat.size N`, the length of the tape). -/
def clockedRun (m N : ℕ) : Option ℕ :=
  TM.run (ofNat TM.Table m.unpair.1) (Nat.size N ^ m.unpair.2 + m.unpair.2) (TM.inputTape N)

open scoped Classical in
/-- `ErrSAT m N`: the clocked machine `m = ⟪c, k⟫` does not halt within `|N|^k + k` steps with the
correct SAT answer (`1` if the CNF coded by `N` is satisfiable, `0` otherwise). -/
noncomputable def ErrSAT (m N : ℕ) : Prop :=
  clockedRun m N ≠ some (if Satisfiable (cnfOfNat N) then 1 else 0)

lemma errSAT_iff (m N : ℕ) :
    ErrSAT m N ↔ clockedRun m N ≠ some (if SatBits (cnfOfNat N) then 1 else 0) := by
  unfold ErrSAT
  have := satisfiable_iff_satBits (cnfOfNat N)
  by_cases h : SatBits (cnfOfNat N)
  · simp [h, this.mpr h]
  · simp [h, mt this.mp h]

lemma primrec_clockedRun : Primrec₂ clockedRun := by
  have hk : Primrec fun p : ℕ × ℕ => p.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hc : Primrec fun p : ℕ × ℕ => p.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hfuel : Primrec fun p : ℕ × ℕ => Nat.size p.2 ^ p.1.unpair.2 + p.1.unpair.2 :=
    Primrec.nat_add.comp (primrec_pow.comp (primrec_size.comp Primrec.snd) hk) hk
  have htape : Primrec TM.inputTape := by
    unfold TM.inputTape
    refine Primrec.list_map (Primrec.list_range.comp primrec_size) ?_
    exact Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (primrec_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2)) (Primrec.const 1))
      (Primrec.const 2) (Primrec.const 1)
  exact TM.primrec_run.comp
    (Primrec.pair ((Primrec.ofNat TM.Table).comp hc) (Primrec.pair hfuel (htape.comp Primrec.snd)))

theorem errSAT_primrec : PrimrecPred fun p : ℕ × ℕ => ErrSAT p.1 p.2 := by
  have hrhs : Primrec fun p : ℕ × ℕ =>
      (some (if SatBits (cnfOfNat p.2) then 1 else 0) : Option ℕ) :=
    Primrec.option_some.comp
      (Primrec.ite (primrecPred_satBits.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))
  exact (Primrec.eq.comp primrec_clockedRun hrhs).not.of_eq fun p => (errSAT_iff p.1 p.2).symm

theorem errSAT_computable : ComputablePred (fun p : ℕ × ℕ => ErrSAT p.1 p.2) :=
  errSAT_primrec.computablePred

/-! ### Sanity check: `ErrSAT` is not trivially true

The machine with the empty table halts at once with output `0`, so it is correct (with any
exponent `k`) on every unsatisfiable instance, however large. -/

lemma TM.run_nil (t : ℕ) (input : List ℕ) : TM.run [] t input = some 0 := by
  have hstep : ∀ c, TM.step [] c = Option.none := fun c => by simp [TM.step, TM.lookup]
  have hD : TM.stepD [] = id := funext fun c => by simp [TM.stepD, hstep]
  simp [TM.run, hD, hstep]

lemma not_errSAT_nil_of_unsat (k N : ℕ) (h : ¬ Satisfiable (cnfOfNat N)) :
    ¬ ErrSAT (Nat.pair (encode ([] : TM.Table)) k) N := by
  unfold ErrSAT clockedRun
  simp [h, TM.run_nil]

/-! ### Record: the earlier `evaln`-clock definition was degenerate

The first version used mathlib's `Nat.Partrec.Code.evaln` as the clock.  `evaln k c n` returns
`none` whenever `k ≤ n` (the input is guarded by the fuel).  Since `N` is exponential in
`|N| = Nat.size N`, the fuel `|N|^k + k` is eventually `≤ N`, and then the old error relation holds
for a trivial reason, so `∀ m, ∃ N, ErrSATEvaln m N` does not express P ≠ NP.  Kept as a record. -/

/-- The old clock (superseded): `evaln (|N|^k + k) c N`. -/
def clockedRunEvaln (m N : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln (Nat.size N ^ m.unpair.2 + m.unpair.2)
    (ofNat Nat.Partrec.Code m.unpair.1) N

open scoped Classical in
/-- The old error relation (superseded by `ErrSAT`). -/
noncomputable def ErrSATEvaln (m N : ℕ) : Prop :=
  clockedRunEvaln m N ≠ some (if Satisfiable (cnfOfNat N) then 1 else 0)

lemma clockedRunEvaln_eq_none {m N : ℕ} (h : Nat.size N ^ m.unpair.2 + m.unpair.2 ≤ N) :
    clockedRunEvaln m N = Option.none := by
  cases hr : clockedRunEvaln m N with
  | none => rfl
  | some x =>
    have := Nat.Partrec.Code.evaln_bound (show x ∈ clockedRunEvaln m N from hr)
    omega

/-- Degeneracy of the old definition: it holds whenever the fuel does not exceed `N`. -/
lemma errSAT_of_fuel_le {m N : ℕ} (h : Nat.size N ^ m.unpair.2 + m.unpair.2 ≤ N) :
    ErrSATEvaln m N := by
  unfold ErrSATEvaln; rw [clockedRunEvaln_eq_none h]; simp

end Step2

section Step2Def
open FFL.FirstOrder.Arithmetic

open scoped Classical in
/-- Σ₁ definition of `ErrSAT`, obtained from the representation theorem `codeOfPartrec'`.
  Bound variables: `#0 = N`, `#1 = m`. -/
noncomputable def errSATDef : Semisentence ℒₒᵣ 2 :=
  (codeOfPartrec' (fun v : List.Vector ℕ 2 ↦
    Part.some (if ErrSAT (v.get 1) (v.get 0) then 1 else 0)))/[‘1’, #0, #1]

theorem errSATDef_sigma1 : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 errSATDef := by
  simp [errSATDef, codeOfPartrec']

open scoped Classical in
theorem errSATDef_spec : ∀ N m, (ℕ ⊧/![N, m] errSATDef) ↔ ErrSAT m N := by
  intro N m
  have hpart : Nat.Partrec' (fun v : List.Vector ℕ 2 ↦
      Part.some (if ErrSAT (v.get 1) (v.get 0) then 1 else 0)) := by
    obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp errSAT_computable
    have hc : Computable fun v : List.Vector ℕ 2 ↦ f (v.get 1, v.get 0) :=
      hf.comp (Primrec.to_comp <| Primrec.pair
        (Primrec.vector_get.comp .id (.const 1)) (Primrec.vector_get.comp .id (.const 0)))
    have : Computable fun v : List.Vector ℕ 2 ↦
        if ErrSAT (v.get 1) (v.get 0) then (1 : ℕ) else 0 :=
      (Computable.cond hc (Computable.const 1) (Computable.const 0)).of_eq fun v ↦ by
        have := congrFun hfe (v.get 1, v.get 0)
        simp only at this
        rw [this]; cases f (v.get 1, v.get 0) <;> simp
    exact Nat.Partrec'.of_part (this.partrec.of_eq fun v ↦ by simp)
  have hspec := codeOfPartrec'_spec hpart (y := 1) (v := ![N, m])
  simpa [errSATDef, Semiformula.eval_substs] using hspec

end Step2Def

end PNPProvability
