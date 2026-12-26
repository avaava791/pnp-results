import PspaceBridge.KPTBridge
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredChecker
import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
import CslibFrontier.Computability.Complexity.Classes.BPP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredReduction
import CslibFrontier.Computability.Complexity.Classes.Space.Closure

set_option autoImplicit false

/-!
# Stage 3: PV-provable circuit upper bounds for PSPACE give BPP algorithms

Let `chk` be a polynomial-time checker (coins `q`) for a language `L` which is *sound*: on a word
outside `L`, against every code, at most a third of its coin strings accept. (Frontier's
`exists_checker_anchoredLanguage` gives such a checker for the `PSPACE`-hard `anchoredLanguage`,
also with perfect completeness; completeness is not needed for the direction proved here.)
Let `r`, `r'` be polynomial-time reductions of `A` and of `Aᶜ` to `L`, and `c : ℕ`.

`psi(x, C, z) = [psiOk x C z]` (`psiFun`, a ternary `pvLang` function symbol `psiSym`), where,
with `(w₁, w₂) := (undelimit C, dropDelimited C)` and `(y, ρ) := (undelimit z, dropDelimited z)`
(total decodings, inverse to `delimit a ++ b`), `psiOk` is true iff `|y| ≠ |x|` or
* (a) `|w₁|, |w₂| ≤ |x|^c + c`,
* (b) `evalCircuitWord (w₁ ++ r y) ∨ evalCircuitWord (w₂ ++ r' y)`,
* (c) `evalCircuitWord (w₁ ++ r y) → chk (r y, w₁, coins (q.eval |r y|) ρ)` and
  `evalCircuitWord (w₂ ++ r' y) → chk (r' y, w₂, coins (q.eval |r' y|) ρ)`, where
  `coins N ρ` is `ρ.take N` padded (in front, by `true`s) to length exactly `N`.

`phi := psi(x, C, z) = [true]` (quantifier-free).

## Main results

* `bpp_of_pv_proves_circuits_of_checker`: for any sound polynomial-time checker, if
  `pvTrue ⊨ ∀x ∃C ∀z phi` then `A ∈ BPP encBits`.
* `bpp_of_pv_proves_circuits`: the same with frontier's checker for `anchoredLanguage`
  (stated with an existential over `q`, `chk`, together with perfect completeness).
* `bpp_of_pv_proves_circuits_pspace`: every `A ∈ PSPACE` has reductions `r`, `r'` to which this
  applies (via `anchoredLanguage_pspaceHard` and `compl_mem_PSPACE`).

## Proof

KPT (`pv_kpt_polytime`) gives `k ≥ 1` polynomial-time student rounds `f i`. The verifier
(`verifier`) on `(y₀, R)` splits `R` into `k·T` blocks (`T = k + 1`) of length
`B = Bp(|y₀|) ≥ q(|r y₀|), q(|r' y₀|)`; in round `j` it asks `C_j := f j (y₀, z_{<j})` and tests the
`T` blocks `b` of the round: a block with `psiOk y₀ C_j (delimit y₀ ++ b) = false` is a genuine
counterexample `z_j`; if there is none, the round outputs `evalCircuitWord (w₁ ++ r y₀)`. By the KPT
winning property some round decides (`exists_decided`). A wrong output needs the checked word to be
outside `L` while all `T` blocks of the deciding round accept (`exists_bad_of_wrong`); this has
probability `≤ 3^{-T}` for each round, since round `j`'s word depends only on earlier blocks
(`round_count`, via `card_filter_split`, `card_pi_mem_le`), and `k · 3^{-T} ≤ 1/3`.
-/

namespace PspaceBridge.Stage3

open Turing.MultiTapeTM Cslib.Encoding FirstOrder Language Cslib.Complexity
open Cslib.Circuits.Boolean (evalCircuitWord computableInPolyTime_evalCircuitWord)

section Psi

/-- Exactly `N` coins out of `ρ`: its first `N` bits, padded in front with `true`s when `ρ` is
shorter (so that the checker always receives a coin string of the exact length `N`). -/
def coins (N : ℕ) (ρ : BW) : BW := Cslib.Complexity.QBFProtocol.padTo N (ρ.take N)

theorem coins_length (N : ℕ) (ρ : BW) : (coins N ρ).length = N := by
  simp only [coins, Cslib.Complexity.QBFProtocol.padTo, List.length_append, List.length_replicate,
    List.length_take]
  omega

theorem coins_of_le {N : ℕ} {ρ : BW} (h : N ≤ ρ.length) : coins N ρ = ρ.take N := by
  simp only [coins, Cslib.Complexity.QBFProtocol.padTo, List.length_take]
  rw [show N - min N ρ.length = 0 by omega]
  rfl

variable (q : Polynomial ℕ) (chk : BW × BW × BW → Bool) (r r' : BW → BW) (c : ℕ)

/-- The Boolean core of `psi`: `x` is the length parameter, `C` codes a pair of circuit codes
`(w₁, w₂)` and `z` codes a pair `(y, ρ)`. -/
def psiOk (x C z : BW) : Bool :=
  (!decide ((undelimit z).length = x.length)) ||
    (decide ((undelimit C).length ≤ x.length ^ c + c) &&
     decide ((dropDelimited C).length ≤ x.length ^ c + c) &&
     (evalCircuitWord ((undelimit C) ++ r (undelimit z)) ||
       evalCircuitWord ((dropDelimited C) ++ r' (undelimit z))) &&
     (!evalCircuitWord ((undelimit C) ++ r (undelimit z)) ||
       chk (r (undelimit z), (undelimit C),
         coins (q.eval (r (undelimit z)).length) (dropDelimited z))) &&
     (!evalCircuitWord ((dropDelimited C) ++ r' (undelimit z)) ||
       chk (r' (undelimit z), (dropDelimited C),
         coins (q.eval (r' (undelimit z)).length) (dropDelimited z))))

variable {q chk r r' c}

theorem psiOk_polytime {γ : Type} {enc : γ ↪ List Bool}
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hr : ComputableInPolyTime r encBits encBits) (hr' : ComputableInPolyTime r' encBits encBits)
    {X C Z : γ → BW} (hX : ComputableInPolyTime X enc encBits)
    (hC : ComputableInPolyTime C enc encBits) (hZ : ComputableInPolyTime Z enc encBits) :
    ComputableInPolyTime (fun g => psiOk q chk r r' c (X g) (C g) (Z g)) enc encBool := by
  have hev := computableInPolyTime_evalCircuitWord
  unfold psiOk coins
  fun_prop


variable (q chk r r' c)

/-- `psi` as a function on packed triples. -/
def psiFun (v : Fin 3 → BW) : BW := [psiOk q chk r r' c (v 0) (v 1) (v 2)]

variable {q chk r r' c}

theorem psiFun_polytime
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hr : ComputableInPolyTime r encBits encBits) (hr' : ComputableInPolyTime r' encBits encBits) :
    ComputableInPolyTime (psiFun q chk r r' c) (encTup 3) encBits :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) (fun b : Bool => [b])).comp
    (psiOk_polytime hchk hr hr' (encTup_proj 0) (encTup_proj 1) (encTup_proj 2))

end Psi

section Alg

variable (q : Polynomial ℕ) (chk : BW × BW × BW → Bool) (r r' : BW → BW) (c : ℕ)
variable (T k : ℕ) (f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW)

/-- Round `j` of the student, extended by `[]` beyond `k`. -/
def F (j : ℕ) (v : Fin (j + 1) → BW) : BW := if h : j < k then f ⟨j, h⟩ v else []

/-- The rejecting blocks of round `j` against the proposal `C`. -/
def rejs (β : ℕ → BW) (y₀ C : BW) (j : ℕ) : List BW :=
  ((List.range T).map fun t => β (j * T + t)).filter
    fun b => !psiOk q chk r r' c y₀ C (delimit y₀ ++ b)

/-- The counterexamples of the first `j` rounds. -/
def hist (β : ℕ → BW) (y₀ : BW) : (j : ℕ) → Fin j → BW
  | 0 => Fin.elim0
  | j + 1 => Fin.snoc (α := fun _ => BW) (hist β y₀ j)
      (delimit y₀ ++ (rejs q chk r r' c T β y₀
        (F k f j (Fin.cons y₀ (hist β y₀ j))) j).headD [])

/-- The proposal of round `j`. -/
def Cof (β : ℕ → BW) (y₀ : BW) (j : ℕ) : BW :=
  F k f j (Fin.cons y₀ (hist q chk r r' c T k f β y₀ j))

/-- Round `j` ends with a decision (no rejecting block). -/
def decided (β : ℕ → BW) (y₀ : BW) (j : ℕ) : Bool :=
  (rejs q chk r r' c T β y₀ (Cof q chk r r' c T k f β y₀ j) j).isEmpty

/-- The decision of round `j`: the answer of the first circuit on `r y₀`. -/
def val (β : ℕ → BW) (y₀ : BW) (j : ℕ) : Bool :=
  evalCircuitWord (undelimit (Cof q chk r r' c T k f β y₀ j) ++ r y₀)

/-- The first decision among the listed rounds (default `false`). -/
def firstDec (β : ℕ → BW) (y₀ : BW) : List ℕ → Bool
  | [] => false
  | j :: js => if decided q chk r r' c T k f β y₀ j then val q chk r r' c T k f β y₀ j
      else firstDec β y₀ js


section AlgPoly

variable {q : Polynomial ℕ} {chk : BW × BW × BW → Bool} {r r' : BW → BW} {c : ℕ}
variable {T k : ℕ} {f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW}
variable (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
  (hr : ComputableInPolyTime r encBits encBits) (hr' : ComputableInPolyTime r' encBits encBits)
  (hf : ∀ i, ComputableInPolyTime (f i) (encTup (i.val + 1)) encBits)
variable {γ : Type} {enc : γ ↪ List Bool} {β : γ → ℕ → BW} {y : γ → BW}
  (hβ : ∀ m, ComputableInPolyTime (fun g => β g m) enc encBits)
  (hy : ComputableInPolyTime y enc encBits)
include hchk hr hr' hf hβ hy

omit hchk hr hr' hβ hy in
theorem F_polytime (j : ℕ) : ComputableInPolyTime (F k f j) (encTup (j + 1)) encBits := by
  by_cases h : j < k
  · have : F k f j = f ⟨j, h⟩ := by funext v; simp [F, h]
    rw [this]; exact hf _
  · have : F k f j = fun _ => [] := by funext v; simp [F, h]
    rw [this]; exact ComputableInPolyTime.const _

omit hf in
theorem rejs_polytime {C : γ → BW} (hC : ComputableInPolyTime C enc encBits) (j : ℕ) :
    ComputableInPolyTime (fun g => rejs q chk r r' c T (β g) (y g) (C g) j) enc
      (encList encBits) := by
  unfold rejs
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.mapConst _ fun t _ => hβ _) ?_
  have := psiOk_polytime (q := q) (c := c) hchk hr hr'
    (hy.comp (ComputableInPolyTime.fst enc encBits))
    (hC.comp (ComputableInPolyTime.fst enc encBits))
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.delimit.comp (hy.comp (ComputableInPolyTime.fst enc encBits)))
      (ComputableInPolyTime.snd enc encBits))
  exact ComputableInPolyTime.bool_not.comp this

theorem hist_polytime : ∀ (j : ℕ) (i : Fin j),
    ComputableInPolyTime (fun g => hist q chk r r' c T k f (β g) (y g) j i) enc encBits
  | 0, i => i.elim0
  | j + 1, i => by
    have ih := hist_polytime j
    have htup : ComputableInPolyTime
        (fun g => (Fin.cons (y g) (hist q chk r r' c T k f (β g) (y g) j) : Fin (j + 1) → BW))
        enc (encTup (j + 1)) := by
      have := encTup_tuple (n := j + 1) (encIn := enc)
        (fun i g => (Fin.cons (y g) (hist q chk r r' c T k f (β g) (y g) j) : Fin (j + 1) → BW) i)
        (fun i => Fin.cases hy (fun i' => ih i') i)
      exact this
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [hist, Fin.snoc_last]
      refine ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hy) ?_
      exact ComputableInPolyTime.listHeadDWithInput
        (rejs_polytime hchk hr hr' hβ hy ((F_polytime hf j).comp htup) j)
        (ComputableInPolyTime.const _)
    · simp only [hist, Fin.snoc_castSucc]
      exact ih i'

omit hchk hr hr' hβ hy hf in
theorem cons_hist_polytime (j : ℕ)
    (ih : ∀ i : Fin j,
      ComputableInPolyTime (fun g => hist q chk r r' c T k f (β g) (y g) j i) enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime
        (fun g => (Fin.cons (y g) (hist q chk r r' c T k f (β g) (y g) j) : Fin (j + 1) → BW))
        enc (encTup (j + 1)) :=
  encTup_tuple (n := j + 1) (encIn := enc)
    (fun i g => (Fin.cons (y g) (hist q chk r r' c T k f (β g) (y g) j) : Fin (j + 1) → BW) i)
    (fun i => Fin.cases hy (fun i' => ih i') i)

theorem Cof_polytime (j : ℕ) :
    ComputableInPolyTime (fun g => Cof q chk r r' c T k f (β g) (y g) j) enc encBits :=
  (F_polytime hf j).comp
    (cons_hist_polytime j (hist_polytime hchk hr hr' hf hβ hy j) hy)

theorem decided_polytime (j : ℕ) :
    ComputableInPolyTime (fun g => decided q chk r r' c T k f (β g) (y g) j) enc encBool :=
  (ComputableInPolyTime.listIsEmpty' encBits).comp
    (rejs_polytime hchk hr hr' hβ hy (Cof_polytime hchk hr hr' hf hβ hy j) j)

theorem val_polytime (j : ℕ) :
    ComputableInPolyTime (fun g => val q chk r r' c T k f (β g) (y g) j) enc encBool :=
  computableInPolyTime_evalCircuitWord.comp
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.undelimit.comp (Cof_polytime hchk hr hr' hf hβ hy j))
      (hr.comp hy))

theorem firstDec_polytime (l : List ℕ) :
    ComputableInPolyTime (fun g => firstDec q chk r r' c T k f (β g) (y g) l) enc encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const _
  | cons j js ih =>
    exact ComputableInPolyTime.ite (decided_polytime hchk hr hr' hf hβ hy j)
      (val_polytime hchk hr hr' hf hβ hy j) ih

end AlgPoly

/-- Block `m` of the random string, of length `Bp(|y₀|)`. -/
def blkOf (Bp : Polynomial ℕ) (a : BW × BW) (m : ℕ) : BW :=
  (a.2.drop (m * Bp.eval a.1.length)).take (Bp.eval a.1.length)

theorem blkOf_polytime (Bp : Polynomial ℕ) (m : ℕ) :
    ComputableInPolyTime (fun a => blkOf Bp a m) (encProd encBits encBits) encBits := by
  unfold blkOf
  have h1 := (ComputableInPolyTime.unary_eval Bp).comp
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits))
  refine ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd encBits encBits)
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const m).prod h1))) h1

/-- The BPP verifier. -/
def verifier (Bp : Polynomial ℕ) (a : BW × BW) : Bool :=
  firstDec q chk r r' c T k f (blkOf Bp a) a.1 (List.range k)

theorem verifier_polytime
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hr : ComputableInPolyTime r encBits encBits) (hr' : ComputableInPolyTime r' encBits encBits)
    (hf : ∀ i, ComputableInPolyTime (f i) (encTup (i.val + 1)) encBits) (Bp : Polynomial ℕ) :
    ComputableInPolyTime (verifier q chk r r' c T k f Bp) (encProd encBits encBits) encBool :=
  firstDec_polytime hchk hr hr' hf (blkOf_polytime Bp) (ComputableInPolyTime.fst encBits encBits) _

/-! ### Semantics of the rounds -/

section Sem

variable {q chk r r' c T k f}

/-- The word checked in a decided round. -/
def Wof (r r' : BW → BW) (y₀ C : BW) : BW :=
  if evalCircuitWord (undelimit C ++ r y₀) then r y₀ else r' y₀

/-- The circuit code used for it. -/
def Codeof (r : BW → BW) (y₀ C : BW) : BW :=
  if evalCircuitWord (undelimit C ++ r y₀) then undelimit C else dropDelimited C

theorem mem_rejs {β : ℕ → BW} {y₀ C b : BW} {j : ℕ} :
    b ∈ rejs q chk r r' c T β y₀ C j ↔
      (∃ t < T, β (j * T + t) = b) ∧ psiOk q chk r r' c y₀ C (delimit y₀ ++ b) = false := by
  simp [rejs, List.mem_filter, List.mem_map, List.mem_range]

/-- In a decided round with `T ≥ 1`, every block of the round accepts the checked word. -/
theorem decided_spec {β : ℕ → BW} {y₀ : BW} {j : ℕ} (hT : 1 ≤ T)
    (hd : decided q chk r r' c T k f β y₀ j = true) :
    ∀ t < T, chk (Wof r r' y₀ (Cof q chk r r' c T k f β y₀ j),
        Codeof r y₀ (Cof q chk r r' c T k f β y₀ j),
        coins (q.eval (Wof r r' y₀ (Cof q chk r r' c T k f β y₀ j)).length) (β (j * T + t)))
        = true := by
  have hall : ∀ t < T, psiOk q chk r r' c y₀ (Cof q chk r r' c T k f β y₀ j)
      (delimit y₀ ++ β (j * T + t)) = true := by
    intro t ht
    by_contra hne
    have hmem : β (j * T + t) ∈ rejs q chk r r' c T β y₀ (Cof q chk r r' c T k f β y₀ j) j :=
      mem_rejs.mpr ⟨⟨t, ht, rfl⟩, by simpa using hne⟩
    unfold decided at hd
    rw [List.isEmpty_iff] at hd
    rw [hd] at hmem
    simp at hmem
  intro t ht
  have h := hall t ht
  have h0 := hall 0 hT
  simp only [psiOk, undelimit_delimit_append, dropDelimited_delimit_append, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_true_eq_false, false_or] at h h0
  unfold Wof Codeof
  split_ifs with ha
  · rcases h.1.2 with h2 | h2
    · simp [ha] at h2
    · exact h2
  · have ha2 : evalCircuitWord (dropDelimited (Cof q chk r r' c T k f β y₀ j) ++ r' y₀) = true := by
      rcases h0.1.1.2 with h' | h'
      · simp [ha] at h'
      · exact h'
    rcases h.2 with h2 | h2
    · simp [ha2] at h2
    · exact h2

theorem firstDec_ne {β : ℕ → BW} {y₀ : BW} {b : Bool} : ∀ l : List ℕ,
    firstDec q chk r r' c T k f β y₀ l ≠ b →
      (∃ j ∈ l, decided q chk r r' c T k f β y₀ j = true ∧ val q chk r r' c T k f β y₀ j ≠ b) ∨
        ∀ j ∈ l, decided q chk r r' c T k f β y₀ j = false
  | [], _ => Or.inr fun j hj => by simp at hj
  | j :: js, h => by
    by_cases hd : decided q chk r r' c T k f β y₀ j = true
    · simp only [firstDec, hd, ite_true] at h
      exact Or.inl ⟨j, List.mem_cons_self .., hd, h⟩
    · simp only [firstDec, hd] at h
      rcases firstDec_ne js h with ⟨j', hj', h'⟩ | h'
      · exact Or.inl ⟨j', List.mem_cons_of_mem _ hj', h'⟩
      · refine Or.inr fun j' hj' => ?_
        rcases List.mem_cons.mp hj' with rfl | hj'
        · simpa using hd
        · exact h' j' hj'

theorem rejs_congr {β β' : ℕ → BW} {y₀ C : BW} {j : ℕ}
    (h : ∀ m < (j + 1) * T, β m = β' m) :
    rejs q chk r r' c T β y₀ C j = rejs q chk r r' c T β' y₀ C j := by
  unfold rejs
  congr 1
  refine List.map_congr_left fun t ht => h _ ?_
  rw [List.mem_range] at ht
  nlinarith

theorem hist_congr {β β' : ℕ → BW} {y₀ : BW} : ∀ j : ℕ, (∀ m < j * T, β m = β' m) →
    hist q chk r r' c T k f β y₀ j = hist q chk r r' c T k f β' y₀ j
  | 0, _ => funext fun i => i.elim0
  | j + 1, h => by
    have ih := hist_congr (y₀ := y₀) j fun m hm => h m (lt_of_lt_of_le hm (by nlinarith))
    simp only [hist, ih, rejs_congr (q := q) (chk := chk) (r := r) (r' := r') (c := c) h]

theorem Cof_congr {β β' : ℕ → BW} {y₀ : BW} {j : ℕ} (h : ∀ m < j * T, β m = β' m) :
    Cof q chk r r' c T k f β y₀ j = Cof q chk r r' c T k f β' y₀ j := by
  simp only [Cof, hist_congr j h]

theorem hist_castLE {β : ℕ → BW} {y₀ : BW} : ∀ (m j : ℕ) (hjm : j ≤ m) (i : Fin j),
    hist q chk r r' c T k f β y₀ m (Fin.castLE hjm i) = hist q chk r r' c T k f β y₀ j i
  | 0, j, hjm, i => by
    obtain rfl : j = 0 := by omega
    exact i.elim0
  | m + 1, j, hjm, i => by
    rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · have : Fin.castLE hjm i = Fin.castSucc (Fin.castLE (by omega) i) := by
        ext; simp
      rw [this]
      simp only [hist, Fin.snoc_castSucc]
      exact hist_castLE m j (by omega) i
    · obtain rfl : j = m + 1 := by omega
      rfl

theorem hist_last {β : ℕ → BW} {y₀ : BW} (m : ℕ) (i : Fin m) :
    hist q chk r r' c T k f β y₀ m i =
      delimit y₀ ++ (rejs q chk r r' c T β y₀ (Cof q chk r r' c T k f β y₀ i) i).headD [] := by
  have := hist_castLE (q := q) (chk := chk) (r := r) (r' := r') (c := c) (T := T) (f := f)
    (β := β) (y₀ := y₀) m (i.val + 1) i.isLt (Fin.last i.val)
  have hi : Fin.castLE i.isLt (Fin.last i.val) = i := by ext; simp
  rw [hi] at this
  rw [this]
  simp only [hist, Fin.snoc_last, Cof]

/-- **Non-stalling.** If the student `f` wins against every sequence of answers in the sense of
KPT for the predicate `psiOk`, some round decides. -/
theorem exists_decided {β : ℕ → BW} {y₀ : BW}
    (hwin : ∀ (x : BW) (zs : Fin k → BW), ∃ i : Fin k,
      psiOk q chk r r' c x
        (f i (Fin.cons x fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩)) (zs i) = true) :
    ∃ j < k, decided q chk r r' c T k f β y₀ j = true := by
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ := hwin y₀ (hist q chk r r' c T k f β y₀ k)
  have hC : f i (Fin.cons y₀ fun j : Fin i.val =>
      hist q chk r r' c T k f β y₀ k ⟨j.val, lt_trans j.isLt i.isLt⟩) =
      Cof q chk r r' c T k f β y₀ i := by
    simp only [Cof, F, i.isLt, dite_true]
    congr 1
    funext j
    refine Fin.cases rfl (fun j' => ?_) j
    simp only [Fin.cons_succ]
    have := hist_castLE (q := q) (chk := chk) (r := r) (r' := r') (c := c) (T := T) (f := f)
      (β := β) (y₀ := y₀) k i.val i.isLt.le j'
    rw [← this]
    rfl
  rw [hC, hist_last] at hi
  have hd := hno i i.isLt
  unfold decided at hd
  set L := rejs q chk r r' c T β y₀ (Cof q chk r r' c T k f β y₀ i) i with hL
  cases hLe : L with
  | nil => rw [hLe] at hd; simp at hd
  | cons b bs =>
    have hb : b ∈ L := by rw [hLe]; exact List.mem_cons_self ..
    rw [hL, mem_rejs] at hb
    rw [hLe] at hi
    simp only [List.headD_cons] at hi
    rw [hb.2] at hi
    exact Bool.false_ne_true hi

theorem decided_congr {β β' : ℕ → BW} {y₀ : BW} {j : ℕ}
    (h : ∀ m < (j + 1) * T, β m = β' m) :
    decided q chk r r' c T k f β y₀ j = decided q chk r r' c T k f β' y₀ j := by
  unfold decided
  rw [Cof_congr (fun m hm => h m (lt_of_lt_of_le hm (by nlinarith))), rejs_congr h]

theorem val_congr {β β' : ℕ → BW} {y₀ : BW} {j : ℕ}
    (h : ∀ m < j * T, β m = β' m) :
    val q chk r r' c T k f β y₀ j = val q chk r r' c T k f β' y₀ j := by
  unfold val
  rw [Cof_congr h]

theorem firstDec_congr {β β' : ℕ → BW} {y₀ : BW} : ∀ l : List ℕ,
    (∀ j ∈ l, ∀ m < (j + 1) * T, β m = β' m) →
    firstDec q chk r r' c T k f β y₀ l = firstDec q chk r r' c T k f β' y₀ l
  | [], _ => rfl
  | j :: js, h => by
    have hj := h j (List.mem_cons_self ..)
    simp only [firstDec, decided_congr hj,
      val_congr (j := j) (fun m hm => hj m (lt_of_lt_of_le hm (Nat.mul_le_mul_right _ (Nat.le_succ j)))),
      firstDec_congr js fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]

end Sem

/-! ### The formula -/

section Formula

variable {q : Polynomial ℕ} {chk : BW × BW × BW → Bool} {r r' : BW → BW} {c : ℕ}

/-- `psi` as a ternary function symbol of `pvLang`. -/
def psiSym (q : Polynomial ℕ) (chk : BW × BW × BW → Bool) (r r' : BW → BW) (c : ℕ)
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hr : ComputableInPolyTime r encBits encBits)
    (hr' : ComputableInPolyTime r' encBits encBits) : pvLang.Functions 3 :=
  ⟨psiFun q chk r r' c, psiFun_polytime hchk hr hr'⟩

/-- The constant `[true]`. -/
def trueSym : pvLang.Functions 0 := ⟨fun _ => [true], ComputableInPolyTime.const _⟩

/-- The quantifier-free formula `psi(x, C, z) = [true]`. -/
def phi (q : Polynomial ℕ) (chk : BW × BW × BW → Bool) (r r' : BW → BW) (c : ℕ)
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hr : ComputableInPolyTime r encBits encBits)
    (hr' : ComputableInPolyTime r' encBits encBits) :
    pvLang.Formula ((Unit ⊕ Unit) ⊕ Unit) :=
  Term.equal
    (Term.func (psiSym q chk r r' c hchk hr hr')
      ![Term.var (Sum.inl (Sum.inl ())), Term.var (Sum.inl (Sum.inr ())), Term.var (Sum.inr ())])
    (Term.func trueSym ![])

theorem phi_isQF
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hr : ComputableInPolyTime r encBits encBits)
    (hr' : ComputableInPolyTime r' encBits encBits) :
    (phi q chk r r' c hchk hr hr').IsQF :=
  BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)

theorem phi_realize
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hr : ComputableInPolyTime r encBits encBits)
    (hr' : ComputableInPolyTime r' encBits encBits) (x C z : BW) :
    (phi q chk r r' c hchk hr hr').Realize (kptVal x C z) ↔ psiOk q chk r r' c x C z = true := by
  change [psiOk q chk r r' c x C z] = [true] ↔ _
  simp

end Formula

end Alg

/-! ### Counting -/

section Counting

open Finset

/-- Counting by splitting off one coordinate. -/
theorem card_filter_split {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {k : ℕ} (j : Fin k)
    (P : (Fin k → X) → Prop) [DecidablePred P] (D M : ℕ)
    (h : ∀ g : Fin k → X, D * #{x : X | P (Function.update g j x)} ≤ M * Fintype.card X) :
    D * #{g : Fin k → X | P g} ≤ M * Fintype.card X ^ k := by
  classical
  let e := Equiv.piSplitAt j (fun _ : Fin k => X)
  have hcard : #{g : Fin k → X | P g} = #{p : X × ({i // i ≠ j} → X) | P (e.symm p)} := by
    refine Finset.card_equiv e (fun g => ?_)
    simp
  have hsum : #{p : X × ({i // i ≠ j} → X) | P (e.symm p)} =
      ∑ rest : {i // i ≠ j} → X, #{x : X | P (e.symm (x, rest))} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun rest _ => ?_
    rw [Finset.card_filter]
  have hupd : ∀ (x : X) (rest : {i // i ≠ j} → X),
      e.symm (x, rest) = Function.update (e.symm (x, rest)) j x := by
    intro x rest
    funext i
    by_cases hi : i = j
    · subst hi; simp [e, Equiv.piSplitAt]
    · simp [Function.update, hi]
  have hX : Fintype.card ({i // i ≠ j} → X) * Fintype.card X = Fintype.card X ^ k := by
    rw [mul_comm, ← Fintype.card_prod, ← Fintype.card_congr e]
    simp
  rw [hcard, hsum, Finset.mul_sum]
  calc ∑ rest : {i // i ≠ j} → X, D * #{x : X | P (e.symm (x, rest))}
      ≤ ∑ _rest : {i // i ≠ j} → X, M * Fintype.card X := by
        refine Finset.sum_le_sum fun rest _ => ?_
        have := h (e.symm ((Classical.arbitrary X : X), rest))
        have hc : #{x : X | P (e.symm (x, rest))} =
            #{x : X | P (Function.update (e.symm ((Classical.arbitrary X : X), rest)) j x)} := by
          congr 1
          refine Finset.filter_congr fun x _ => ?_
          rw [hupd x rest]
          have : Function.update (e.symm (x, rest)) j x =
              Function.update (e.symm ((Classical.arbitrary X : X), rest)) j x := by
            funext i
            by_cases hi : i = j
            · subst hi; simp
            · simp [Function.update, hi, e, Equiv.piSplitAt]
          rw [this]
        rw [hc]; exact this
    _ = M * Fintype.card X ^ k := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hX]; ring

/-- `T` independent blocks each accepted with probability at most `1/3`. -/
theorem card_pi_mem_le {T B : ℕ} (Acc : Finset (Fin B → Bool)) (hAcc : 3 * #Acc ≤ 2 ^ B) :
    3 ^ T * #{x : Fin T → Fin B → Bool | ∀ t, x t ∈ Acc} ≤ (2 ^ B) ^ T := by
  have : #{x : Fin T → Fin B → Bool | ∀ t, x t ∈ Acc} = #Acc ^ T := by
    rw [← Fintype.card_piFinset_const Acc T]
    congr 1
    ext x
    simp [Fintype.mem_piFinset]
  rw [this, ← mul_pow]
  exact Nat.pow_le_pow_left hAcc T

/-- The blocks of a structured random string `g` (round, repetition, bit). -/
def βg {k T B : ℕ} (g : Fin k → Fin T → Fin B → Bool) (m : ℕ) : BW :=
  if h : m < k * T then
    List.ofFn (g ⟨m / T, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 => by
      subst h0; simp at h)).mpr h⟩ ⟨m % T, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
      subst h0; simp at h)⟩)
  else []

theorem βg_update_ne {k T B : ℕ} (g : Fin k → Fin T → Fin B → Bool) (j : Fin k)
    (x : Fin T → Fin B → Bool) {m : ℕ} (hm : m < j.val * T) :
    βg (Function.update g j x) m = βg g m := by
  unfold βg
  split_ifs with h
  · congr 1
    rw [Function.update_of_ne]
    intro heq
    have : m / T = j.val := congrArg Fin.val heq
    have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm
    have := (Nat.div_lt_iff_lt_mul hT).mpr hm
    omega
  · rfl

theorem βg_update_eq {k T B : ℕ} (g : Fin k → Fin T → Fin B → Bool) (j : Fin k)
    (x : Fin T → Fin B → Bool) (t : Fin T) :
    βg (Function.update g j x) (j.val * T + t.val) = List.ofFn (x t) := by
  have hT : 0 < T := Fin.pos t
  have hlt : j.val * T + t.val < k * T := by
    have := j.isLt; have := t.isLt; nlinarith
  have hdiv : (j.val * T + t.val) / T = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt t.isLt]; simp
  have hmod : (j.val * T + t.val) % T = t.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  unfold βg
  simp only [hlt, ↓reduceDIte]
  have h1 : (⟨(j.val * T + t.val) / T, (Nat.div_lt_iff_lt_mul hT).mpr hlt⟩ : Fin k) = j := by
    ext; exact hdiv
  have h2 : (⟨(j.val * T + t.val) % T, Nat.mod_lt _ hT⟩ : Fin T) = t := by
    ext; exact hmod
  simp only [h1, h2, Function.update_self]

end Counting

section Main

open Finset

variable {q : Polynomial ℕ} {chk : BW × BW × BW → Bool} {r r' : BW → BW} {c : ℕ}
variable {T k : ℕ} {f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW}

/-- The bad event of round `j`: the checked word is outside the language and all `T` blocks of
the round accept it. -/
def Bad (q : Polynomial ℕ) (chk : BW × BW × BW → Bool) (r r' : BW → BW) (c T k : ℕ)
    (f : ∀ i : Fin k, (Fin (i.val + 1) → BW) → BW) (L : Set BW) (y₀ : BW) {B : ℕ}
    (j : Fin k) (g : Fin k → Fin T → Fin B → Bool) : Prop :=
  Wof r r' y₀ (Cof q chk r r' c T k f (βg g) y₀ j) ∉ L ∧
    ∀ t : Fin T, chk (Wof r r' y₀ (Cof q chk r r' c T k f (βg g) y₀ j),
      Codeof r y₀ (Cof q chk r r' c T k f (βg g) y₀ j),
      coins (q.eval (Wof r r' y₀ (Cof q chk r r' c T k f (βg g) y₀ j)).length)
        (βg g (j.val * T + t.val))) = true

open Classical in
theorem round_count (L : Set BW)
    (hsound : ∀ y, y ∉ L → ∀ w : BW,
      3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
        2 ^ q.eval y.length)
    (y₀ : BW) {B : ℕ} (hB : q.eval (r y₀).length ≤ B ∧ q.eval (r' y₀).length ≤ B)
    (j : Fin k) :
    3 ^ T * #{g : Fin k → Fin T → Fin B → Bool | Bad q chk r r' c T k f L y₀ j g} ≤
      ((2 ^ B) ^ T) ^ k := by
  classical
  have hX : Fintype.card (Fin T → Fin B → Bool) = (2 ^ B) ^ T := by simp
  rw [← hX, ← one_mul (Fintype.card _ ^ k)]
  refine card_filter_split j _ (3 ^ T) 1 fun g => ?_
  rw [one_mul, hX]
  set C₀ := Cof q chk r r' c T k f (βg g) y₀ j with hC₀
  set W₀ := Wof r r' y₀ C₀ with hW₀
  set Code₀ := Codeof r y₀ C₀
  set Q := q.eval W₀.length with hQ
  have hCx : ∀ x, Cof q chk r r' c T k f (βg (Function.update g j x)) y₀ j = C₀ := fun x =>
    Cof_congr fun m hm => βg_update_ne g j x hm
  let Acc : Finset (Fin B → Bool) := {b | chk (W₀, Code₀, coins Q (List.ofFn b)) = true}
  by_cases hW : W₀ ∈ L
  · have : #{x : Fin T → Fin B → Bool | Bad q chk r r' c T k f L y₀ j (Function.update g j x)}
        = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hbad
      exact hbad.1 (by rw [hCx x]; exact hW)
    rw [this]; simp
  · have hsub : ({x : Fin T → Fin B → Bool | Bad q chk r r' c T k f L y₀ j
        (Function.update g j x)} : Finset _) ⊆
        (({x : Fin T → Fin B → Bool | ∀ t, x t ∈ Acc}) : Finset _) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro t
      have h := hx.2 t
      rw [hCx x, βg_update_eq] at h
      simpa [Acc] using h
    have hQB : Q ≤ B := by
      simp only [hQ, hW₀, Wof]; split_ifs
      · exact hB.1
      · exact hB.2
    have hAcc : 3 * #Acc ≤ 2 ^ B := by
      have hAcc' : Acc = (({b : Fin B → Bool | chk (W₀, Code₀, (List.ofFn b).take Q) = true}) :
          Finset (Fin B → Bool)) :=
        Finset.filter_congr fun b _ => by
          rw [coins_of_le (by rw [List.length_ofFn]; exact hQB)]
      have h1 : #Acc = 2 ^ (B - Q) *
          #{ρ : Fin Q → Bool | chk (W₀, Code₀, List.ofFn ρ) = true} := by
        rw [hAcc']
        exact Cslib.BitString.card_filter_take hQB (fun l => chk (W₀, Code₀, l) = true)
      have h2 := hsound W₀ hW Code₀
      rw [h1]
      calc 3 * (2 ^ (B - Q) * #{ρ : Fin Q → Bool | chk (W₀, Code₀, List.ofFn ρ) = true})
          = 2 ^ (B - Q) * (3 * #{ρ : Fin Q → Bool | chk (W₀, Code₀, List.ofFn ρ) = true}) := by
            ring
        _ ≤ 2 ^ (B - Q) * 2 ^ Q := Nat.mul_le_mul_left _ h2
        _ = 2 ^ B := by rw [← pow_add, Nat.sub_add_cancel hQB]
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans (card_pi_mem_le Acc hAcc)

/-- A wrong final answer comes from a bad round. -/
theorem exists_bad_of_wrong (L A : Set BW) (hred : ∀ y, y ∈ A ↔ r y ∈ L)
    (hred' : ∀ y, y ∉ A ↔ r' y ∈ L) (hT : 1 ≤ T)
    (hwin : ∀ (x : BW) (zs : Fin k → BW), ∃ i : Fin k,
      psiOk q chk r r' c x
        (f i (Fin.cons x fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩)) (zs i) = true)
    (y₀ : BW) (b : Bool) (hb : b = true ↔ y₀ ∈ A) {B : ℕ} (g : Fin k → Fin T → Fin B → Bool)
    (hwrong : firstDec q chk r r' c T k f (βg g) y₀ (List.range k) ≠ b) :
    ∃ j : Fin k, Bad q chk r r' c T k f L y₀ j g := by
  rcases firstDec_ne _ hwrong with ⟨j, hj, hd, hv⟩ | hall
  · have hjk : j < k := List.mem_range.mp hj
    refine ⟨⟨j, hjk⟩, ?_, fun t => decided_spec hT hd t t.isLt⟩
    unfold val at hv
    simp only [Wof]
    split_ifs with ha
    · rw [ha] at hv
      have : y₀ ∉ A := fun hy => hv (hb.mpr hy).symm
      rwa [hred] at this
    · rw [Bool.not_eq_true] at ha
      rw [ha] at hv
      have : y₀ ∈ A := by
        rw [← hb]; cases b
        · exact absurd rfl hv
        · rfl
      intro h'
      exact (hred' y₀).mpr h' this
  · obtain ⟨j, hjk, hd⟩ := exists_decided (T := T) (β := βg g) (y₀ := y₀) hwin
    have := hall j (List.mem_range.mpr hjk)
    rw [hd] at this
    exact Bool.noConfusion this

/-- Splitting a random string of length `k * T * B` into blocks. -/
def blockEquiv (k T B : ℕ) : (Fin (k * T * B) → Bool) ≃ (Fin k → Fin T → Fin B → Bool) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)).trans
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _))

theorem blockEquiv_apply (k T B : ℕ) (ρ : Fin (k * T * B) → Bool) (j : Fin k) (t : Fin T)
    (i : Fin B) : blockEquiv k T B ρ j t i = ρ (finProdFinEquiv (finProdFinEquiv (j, t), i)) :=
  rfl

theorem blkOf_eq (Bp : Polynomial ℕ) (y₀ : BW) (ρ : Fin (k * T * Bp.eval y₀.length) → Bool)
    {m : ℕ} (hm : m < k * T) :
    blkOf Bp (y₀, List.ofFn ρ) m = βg (blockEquiv k T (Bp.eval y₀.length) ρ) m := by
  set B := Bp.eval y₀.length with hBdef
  have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm
  have hmB : m * B + B ≤ k * T * B := by
    have : m + 1 ≤ k * T := hm
    nlinarith
  unfold blkOf βg
  simp only [hm, ↓reduceDIte]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, ← hBdef]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, blockEquiv_apply]
    congr 1
    ext
    simp only [finProdFinEquiv_apply_val]
    have := Nat.mod_add_div m T
    simp only [List.length_ofFn] at h2
    rw [← hBdef]
    nlinarith

/-- **Error bound for one instance.** -/
theorem wrong_count (L A : Set BW) (hred : ∀ y, y ∈ A ↔ r y ∈ L)
    (hred' : ∀ y, y ∉ A ↔ r' y ∈ L)
    (hsound : ∀ y, y ∉ L → ∀ w : BW,
      3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
        2 ^ q.eval y.length)
    (hT : 1 ≤ T) (h3 : 3 * k ≤ 3 ^ T)
    (hwin : ∀ (x : BW) (zs : Fin k → BW), ∃ i : Fin k,
      psiOk q chk r r' c x
        (f i (Fin.cons x fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩)) (zs i) = true)
    (Bp : Polynomial ℕ) (y₀ : BW) (b : Bool) (hb : b = true ↔ y₀ ∈ A)
    (hB : q.eval (r y₀).length ≤ Bp.eval y₀.length ∧ q.eval (r' y₀).length ≤ Bp.eval y₀.length) :
    3 * #{ρ : Fin (k * T * Bp.eval y₀.length) → Bool |
        verifier q chk r r' c T k f Bp (y₀, List.ofFn ρ) ≠ b} ≤
      2 ^ (k * T * Bp.eval y₀.length) := by
  classical
  set B := Bp.eval y₀.length with hBdef
  have hV : ∀ ρ : Fin (k * T * B) → Bool, verifier q chk r r' c T k f Bp (y₀, List.ofFn ρ) =
      firstDec q chk r r' c T k f (βg (blockEquiv k T B ρ)) y₀ (List.range k) := fun ρ =>
    firstDec_congr _ fun j hj m hm => blkOf_eq Bp y₀ ρ
      (lt_of_lt_of_le hm (Nat.mul_le_mul_right _ (List.mem_range.mp hj)))
  have hcard : #{ρ : Fin (k * T * B) → Bool |
        verifier q chk r r' c T k f Bp (y₀, List.ofFn ρ) ≠ b} =
      #{g : Fin k → Fin T → Fin B → Bool |
        firstDec q chk r r' c T k f (βg g) y₀ (List.range k) ≠ b} :=
    Finset.card_equiv (blockEquiv k T B) (fun ρ => by simp [hV])
  have hsub : ({g : Fin k → Fin T → Fin B → Bool |
        firstDec q chk r r' c T k f (βg g) y₀ (List.range k) ≠ b} : Finset _) ⊆
      Finset.univ.biUnion fun j : Fin k =>
        ({g : Fin k → Fin T → Fin B → Bool | Bad q chk r r' c T k f L y₀ j g} : Finset _) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨j, hj⟩ := exists_bad_of_wrong L A hred hred' hT hwin y₀ b hb g hg
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨j, hj⟩
  have hpow : ((2 ^ B) ^ T) ^ k = 2 ^ (k * T * B) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  have hbound : 3 ^ T * #{g : Fin k → Fin T → Fin B → Bool |
        firstDec q chk r r' c T k f (βg g) y₀ (List.range k) ≠ b} ≤ k * 2 ^ (k * T * B) := by
    calc _ ≤ 3 ^ T * ∑ j : Fin k,
          #({g : Fin k → Fin T → Fin B → Bool | Bad q chk r r' c T k f L y₀ j g} : Finset _) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ j : Fin k, 3 ^ T *
          #({g : Fin k → Fin T → Fin B → Bool | Bad q chk r r' c T k f L y₀ j g} : Finset _) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin k, ((2 ^ B) ^ T) ^ k :=
          Finset.sum_le_sum fun j _ => round_count L hsound y₀ hB j
      _ = k * 2 ^ (k * T * B) := by simp [hpow]
  rw [hcard]
  have h3T : 0 < 3 ^ T := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ h3T
  calc 3 ^ T * (3 * #{g : Fin k → Fin T → Fin B → Bool |
        firstDec q chk r r' c T k f (βg g) y₀ (List.range k) ≠ b})
      = 3 * (3 ^ T * #{g : Fin k → Fin T → Fin B → Bool |
        firstDec q chk r r' c T k f (βg g) y₀ (List.range k) ≠ b}) := by ring
    _ ≤ 3 * (k * 2 ^ (k * T * B)) := Nat.mul_le_mul_left _ hbound
    _ = (3 * k) * 2 ^ (k * T * B) := by ring
    _ ≤ 3 ^ T * 2 ^ (k * T * B) := Nat.mul_le_mul_right _ h3

end Main

/-! ### The main theorem -/

section Final

open Finset Cslib.Logic.FO

/-- **BPP from PV-provable circuit upper bounds, for any sound checker.** Let `chk` be a
polynomial-time checker for `L` that is sound (on words outside `L`, against every code, at most a
third of its coins accept), let `r`, `r'` be polynomial-time reductions of `A` and of its
complement to `L`, and let `φ := psi(x, C, z) = [true]`. If `pvTrue ⊨ ∀x ∃C ∀z φ`, then
`A ∈ BPP`. -/
theorem bpp_of_pv_proves_circuits_of_checker {L : Set BW} (q : Polynomial ℕ)
    (chk : BW × BW × BW → Bool)
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hsound : ∀ y, y ∉ L → ∀ w : BW,
      3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
        2 ^ q.eval y.length)
    {A : Set BW} {r r' : BW → BW} (hr : ComputableInPolyTime r encBits encBits)
    (hr' : ComputableInPolyTime r' encBits encBits)
    (hred : ∀ y, y ∈ A ↔ r y ∈ L) (hred' : ∀ y, y ∉ A ↔ r' y ∈ L) (c : ℕ)
    (h : Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (phi q chk r r' c hchk hr hr'))))) :
    A ∈ BPP encBits := by
  obtain ⟨k, hk, f, hf, hwin⟩ := pv_kpt_polytime _ (phi_isQF hchk hr hr') h
  have hwin' : ∀ (x : BW) (zs : Fin k → BW), ∃ i : Fin k,
      psiOk q chk r r' c x
        (f i (Fin.cons x fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩)) (zs i) = true :=
    fun x zs => (hwin x zs).imp fun i hi => (phi_realize hchk hr hr' _ _ _).mp hi
  obtain ⟨P₁, hP₁⟩ := hr.exists_polynomial_eval_length_le q
  obtain ⟨P₂, hP₂⟩ := hr'.exists_polynomial_eval_length_le q
  let Bp : Polynomial ℕ := P₁ + P₂
  have hB : ∀ y₀ : BW, q.eval (r y₀).length ≤ Bp.eval y₀.length ∧
      q.eval (r' y₀).length ≤ Bp.eval y₀.length := by
    intro y₀
    have h1 := hP₁ y₀
    have h2 := hP₂ y₀
    simp only [Bp, Polynomial.eval_add]
    exact ⟨le_trans h1 (Nat.le_add_right _ _), le_trans h2 (Nat.le_add_left _ _)⟩
  have h3 : 3 * k ≤ 3 ^ (k + 1) := by
    have : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]; omega
  let p : Polynomial ℕ := Polynomial.C (k * (k + 1)) * Bp
  have hN : ∀ y₀ : BW, p.eval (encBits y₀).length = k * (k + 1) * Bp.eval y₀.length := by
    intro y₀; simp only [p, Polynomial.eval_mul, Polynomial.eval_C]; rfl
  refine (mem_BPP).mpr ⟨p, verifier q chk r r' c (k + 1) k f Bp,
    verifier_polytime q chk r r' c (k + 1) k f hchk hr hr' hf Bp, fun y₀ => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have key := wrong_count L A hred hred' hsound (by omega) h3 hwin' Bp y₀ true
      (by simpa using hy) (hB y₀)
    show 2 * 2 ^ p.eval (encBits y₀).length ≤ 3 * #{ρ : Fin (p.eval (encBits y₀).length) → Bool |
      verifier q chk r r' c (k + 1) k f Bp (y₀, List.ofFn ρ) = true}
    rw [hN]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k * (k + 1) * Bp.eval y₀.length) → Bool)))
      (p := fun ρ => verifier q chk r r' c (k + 1) k f Bp (y₀, List.ofFn ρ) = true)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
    simp only [ne_eq] at key
    have hkey : 3 * #(Finset.univ.filter fun ρ : Fin (k * (k + 1) * Bp.eval y₀.length) → Bool =>
        ¬ verifier q chk r r' c (k + 1) k f Bp (y₀, List.ofFn ρ) = _) ≤ _ := key
    omega
  · have key := wrong_count L A hred hred' hsound (by omega) h3 hwin' Bp y₀ false
      (by simpa using hy) (hB y₀)
    show 2 * 2 ^ p.eval (encBits y₀).length ≤ 3 * #{ρ : Fin (p.eval (encBits y₀).length) → Bool |
      verifier q chk r r' c (k + 1) k f Bp (y₀, List.ofFn ρ) = false}
    rw [hN]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k * (k + 1) * Bp.eval y₀.length) → Bool)))
      (p := fun ρ => verifier q chk r r' c (k + 1) k f Bp (y₀, List.ofFn ρ) = false)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
    simp only [ne_eq] at key
    have hkey : 3 * #(Finset.univ.filter fun ρ : Fin (k * (k + 1) * Bp.eval y₀.length) → Bool =>
        ¬ verifier q chk r r' c (k + 1) k f Bp (y₀, List.ofFn ρ) = _) ≤ _ := key
    omega

open Cslib.Complexity.QBFProtocol Cslib.Circuits Cslib.Circuits.Boolean in
/-- **Main theorem (Stage 3).** There is a polynomial-time checker `chk` for frontier's
`PSPACE`-hard `anchoredLanguage`, with polynomially many coins `q`, which accepts every word of the
language together with the code of any correct circuit for the language at that length (perfect
completeness) and is sound (on words outside the language, against every code, at most a third of
the coin strings accept), such that for every `A` reducing to `anchoredLanguage` (by `r`) whose complement
also reduces to it (by `r'`), and every size exponent `c`: if `∀x ∃C ∀z psi(x,C,z) = [true]` is a
semantic consequence of `pvTrue` (`pvTrue ⊨`, not derivability in PV₁), then `A ∈ BPP`. -/
theorem bpp_of_pv_proves_circuits :
    ∃ (q : Polynomial ℕ) (chk : BW × BW × BW → Bool)
      (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool),
      (∀ (y : List Bool) (C : Circuit signature y.length 1),
        C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
        y ∈ anchoredLanguage →
        ∀ ρ : Fin (q.eval y.length) → Bool, chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
      (∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
        3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
          2 ^ q.eval y.length) ∧
      ∀ (A : Set BW) (r r' : BW → BW) (hr : ComputableInPolyTime r encBits encBits)
        (hr' : ComputableInPolyTime r' encBits encBits),
        (∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) → (∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage) →
        ∀ c : ℕ, Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
          (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (phi q chk r r' c hchk hr hr')))) →
        A ∈ BPP encBits := by
  obtain ⟨q, chk, hchk, hcomp, hsound⟩ := exists_checker_anchoredLanguage
  exact ⟨q, chk, hchk, hcomp, hsound, fun A r r' hr hr' hred hred' c h =>
    bpp_of_pv_proves_circuits_of_checker (L := {w | w ∈ anchoredLanguage}) q chk hchk
      hsound hr hr' hred hred' c h⟩

open Cslib.Complexity.QBFProtocol in
/-- Every `PSPACE` problem has the two reductions required by `bpp_of_pv_proves_circuits`. -/
theorem exists_reductions_of_mem_PSPACE {A : Set BW} (hA : A ∈ PSPACE encBits) :
    ∃ r r' : BW → BW, ComputableInPolyTime r encBits encBits ∧
      ComputableInPolyTime r' encBits encBits ∧
      (∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) ∧ (∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage) := by
  obtain ⟨r, hr, hred⟩ := anchoredLanguage_pspaceHard encBits A hA
  obtain ⟨r', hr', hred'⟩ := anchoredLanguage_pspaceHard encBits Aᶜ (compl_mem_PSPACE hA)
  exact ⟨r, r', hr, hr', hred, fun y => hred' y⟩

/-- **PSPACE version.** With frontier's checker: for every `A ∈ PSPACE` there are reductions
`r`, `r'` such that, for every `c`, PV-provability (in `pvTrue`) of the circuit-correctness
sentence for `(r, r', c)` puts `A` in `BPP`. -/
theorem bpp_of_pv_proves_circuits_pspace :
    ∃ (q : Polynomial ℕ) (chk : BW × BW × BW → Bool)
      (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool),
      ∀ A : Set BW, A ∈ PSPACE encBits →
        ∃ (r r' : BW → BW) (hr : ComputableInPolyTime r encBits encBits)
          (hr' : ComputableInPolyTime r' encBits encBits),
          ∀ c : ℕ, Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
            (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (phi q chk r r' c hchk hr hr')))) →
          A ∈ BPP encBits := by
  obtain ⟨q, chk, hchk, -, -, hmain⟩ := bpp_of_pv_proves_circuits
  refine ⟨q, chk, hchk, fun A hA => ?_⟩
  obtain ⟨r, r', hr, hr', hred, hred'⟩ := exists_reductions_of_mem_PSPACE hA
  exact ⟨r, r', hr, hr', fun c h => hmain A r r' hr hr' hred hred' c h⟩

end Final

end PspaceBridge.Stage3
