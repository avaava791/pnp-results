import PspaceBridge.Stage3
import CslibFrontier.Computability.Circuit.Boolean.PPoly

set_option autoImplicit false

/-!
# Stage 3, sanity: the hypothesis is satisfiable in the intended situation

`bpp_of_pv_proves_circuits_pspace` (Stage 3) concludes `A ∈ BPP` from the hypothesis that
`∀x ∃C ∀z phi(q, chk, r, r', c)` is a semantic consequence of `pvTrue`.  For this to be a
meaningful (non-vacuous) statement, the sentence must at least be *true* in the standard model
whenever the `PSPACE`-hard language has small circuits.  One pair of circuit codes `C` (chosen
from `|x|`) has to serve all `y` with `|y| = |x|`, so the reductions must be *length-regular*:
`|r y|` depends only on `|y|`.

## Main results

* `exists_regular_reductions_of_mem_PSPACE`: every `A ∈ PSPACE` has polynomial-time reductions
  `r` (of `A`) and `r'` (of `Aᶜ`) to `anchoredLanguage` with `|r y| = P(|y|)`, `|r' y| = P'(|y|)`
  (pad with leading `true`s, which do not change membership).
* `bpp_of_pv_proves_circuits_pspace_regular`: Stage 3's main theorem with these reductions.
* `pv_hypothesis_true_of_circuits`: for any checker with perfect completeness and length-regular
  reductions, if `anchoredLanguage` has circuits with codes of size `≤ m^d + d`, then for some `c`
  the standard model satisfies `∀x ∃C ∀z phi(q, chk, r, r', c)`.
* `circuits_of_phi_true`: conversely, for a sound checker, truth of that sentence in the standard
  model gives, for every `n`, circuit codes of length `≤ n ^ c + c` deciding `A` (via `r`) and `Aᶜ`
  (via `r'`) on inputs of length `n`.
* `circuits_of_mem_PPoly`: `anchoredLanguage ∈ P/poly` gives such circuits.
* `pspace_bridge_final`: the combined statement.
-/

namespace PspaceBridge.Stage3

open Turing.MultiTapeTM Cslib.Encoding FirstOrder Language Cslib.Complexity Cslib.Logic.FO
open Cslib.Complexity.QBFProtocol Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Length-regular reductions -/

/-- Padding a reduction to `anchoredLanguage` with leading `true`s to a polynomial length. -/
theorem exists_regular_reduction {S : BW → Prop} {r : BW → BW}
    (hr : ComputableInPolyTime r encBits encBits) (hred : ∀ y, S y ↔ r y ∈ anchoredLanguage) :
    ∃ (r₂ : BW → BW) (P : Polynomial ℕ), ComputableInPolyTime r₂ encBits encBits ∧
      (∀ y, S y ↔ r₂ y ∈ anchoredLanguage) ∧ ∀ y, (r₂ y).length = P.eval y.length := by
  obtain ⟨P, hP⟩ := hr.exists_polynomial_eval_length_le Polynomial.X
  have hP' : ∀ y, (r y).length ≤ P.eval y.length := fun y => by
    simpa using hP y
  refine ⟨fun y => padTo (P.eval y.length) (r y), P, ?_, fun y => ?_, fun y => ?_⟩
  · exact computableInPolyTime_padTo
      ((ComputableInPolyTime.unary_eval P).comp ComputableInPolyTime.length_bits) hr
  · simp only [padTo]
    rw [hred, replicate_append_mem_anchoredLanguage]
  · have := hP' y
    simp only [padTo, List.length_append, List.length_replicate]
    omega

/-- **Length-regular reductions.** Every `PSPACE` problem `A` reduces to `anchoredLanguage`, and
so does its complement, by polynomial-time maps whose output length is a polynomial in the input
length. -/
theorem exists_regular_reductions_of_mem_PSPACE {A : Set BW} (hA : A ∈ PSPACE encBits) :
    ∃ (r r' : BW → BW) (P P' : Polynomial ℕ), ComputableInPolyTime r encBits encBits ∧
      ComputableInPolyTime r' encBits encBits ∧
      (∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) ∧ (∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage) ∧
      (∀ y, (r y).length = P.eval y.length) ∧ (∀ y, (r' y).length = P'.eval y.length) := by
  obtain ⟨r₀, r₀', hr₀, hr₀', hred₀, hred₀'⟩ := exists_reductions_of_mem_PSPACE hA
  obtain ⟨r, P, hr, hred, hP⟩ := exists_regular_reduction hr₀ hred₀
  obtain ⟨r', P', hr', hred', hP'⟩ := exists_regular_reduction hr₀' hred₀'
  exact ⟨r, r', P, P', hr, hr', hred, hred', hP, hP'⟩

/-- **Stage 3 with length-regular reductions.** -/
theorem bpp_of_pv_proves_circuits_pspace_regular :
    ∃ (q : Polynomial ℕ) (chk : BW × BW × BW → Bool)
      (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool),
      (∀ (y : List Bool) (C : Circuit signature y.length 1),
        C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
        y ∈ anchoredLanguage →
        ∀ ρ : Fin (q.eval y.length) → Bool, chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
      (∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
        3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
          2 ^ q.eval y.length) ∧
      ∀ A : Set BW, A ∈ PSPACE encBits →
        ∃ (r r' : BW → BW) (P P' : Polynomial ℕ) (hr : ComputableInPolyTime r encBits encBits)
          (hr' : ComputableInPolyTime r' encBits encBits),
          (∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) ∧ (∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage) ∧
          (∀ y, (r y).length = P.eval y.length) ∧ (∀ y, (r' y).length = P'.eval y.length) ∧
          ∀ c : ℕ, Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
            (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (phi q chk r r' c hchk hr hr')))) →
          A ∈ BPP encBits := by
  obtain ⟨q, chk, hchk, hcomp, hsound, hmain⟩ := bpp_of_pv_proves_circuits
  refine ⟨q, chk, hchk, hcomp, hsound, fun A hA => ?_⟩
  obtain ⟨r, r', P, P', hr, hr', hred, hred', hP, hP'⟩ :=
    exists_regular_reductions_of_mem_PSPACE hA
  exact ⟨r, r', P, P', hr, hr', hred, hred', hP, hP', fun c h => hmain A r r' hr hr' hred hred' c h⟩

/-! ### Arithmetic -/

/-- A polynomially bounded function is bounded by `n ^ c + c` for some `c`. -/
theorem exists_pow_add_bound {f : ℕ → ℕ} (hf : Cslib.PolynomiallyBounded f) :
    ∃ c : ℕ, ∀ n, f n ≤ n ^ c + c := by
  obtain ⟨d, hd⟩ := hf
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hd
  obtain ⟨m, hm⟩ := hd
  obtain ⟨M, hM⟩ := ((Set.finite_Iio m).image f).bddAbove
  refine ⟨max d M + 1, fun n => ?_⟩
  rcases Nat.lt_or_ge n m with hn | hn
  · have : f n ≤ M := hM ⟨n, hn, rfl⟩
    have : M ≤ max d M := le_max_right _ _
    omega
  · have h1 := hm n hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : (0 : ℕ) ^ d ≤ 1 := by
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · simp [hd0]
        · simp [Nat.zero_pow hd0]
      omega
    · have : n ^ d ≤ n ^ (max d M + 1) :=
        Nat.pow_le_pow_right h0 (by omega)
      omega

/-! ### The sentence is true in the standard model -/

/-- Completeness transported to circuits indexed by any `m = |y|`, with `coins`. -/
theorem chk_coins_of_complete {q : Polynomial ℕ} {chk : BW × BW × BW → Bool}
    (hcomp : ∀ (y : List Bool) (C : Circuit signature y.length 1),
      C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
      y ∈ anchoredLanguage →
      ∀ ρ : Fin (q.eval y.length) → Bool, chk (y, evalPrefix C, List.ofFn ρ) = true)
    {m : ℕ} (C : Circuit signature m 1)
    (hC : C.Computes interpretation (single (anchoredLanguage.slice m)))
    {y : BW} (hy : y.length = m) (hyL : y ∈ anchoredLanguage) (ρ : BW) :
    chk (y, evalPrefix C, coins (q.eval y.length) ρ) = true := by
  subst hy
  have hl := coins_length (q.eval y.length) ρ
  have h := hcomp y C hC hyL
    (fun i => (coins (q.eval y.length) ρ)[i.val]'(by rw [hl]; exact i.isLt))
  have heq : List.ofFn (fun i : Fin (q.eval y.length) =>
      (coins (q.eval y.length) ρ)[i.val]'(by rw [hl]; exact i.isLt)) =
      coins (q.eval y.length) ρ := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp
  rw [heq] at h
  exact h

/-- **The PV hypothesis is true when `anchoredLanguage` has small circuits.** For any checker
`chk` with perfect completeness and length-regular reductions `r`, `r'` of `A` and `Aᶜ`, if the
slices of `anchoredLanguage` have circuits whose codes have length `≤ m ^ d + d`, then for some
`c` the standard model satisfies `∀x ∃C ∀z phi(q, chk, r, r', c)`. Hence the hypothesis of Stage 3
is not vacuous: it is a true sentence whose `pvTrue`-provability is the actual assumption. -/
theorem pv_hypothesis_true_of_circuits {q : Polynomial ℕ} {chk : BW × BW × BW → Bool}
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hcomp : ∀ (y : List Bool) (C : Circuit signature y.length 1),
      C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
      y ∈ anchoredLanguage →
      ∀ ρ : Fin (q.eval y.length) → Bool, chk (y, evalPrefix C, List.ofFn ρ) = true)
    {A : Set BW} {r r' : BW → BW} (hr : ComputableInPolyTime r encBits encBits)
    (hr' : ComputableInPolyTime r' encBits encBits)
    (hred : ∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) (hred' : ∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage)
    {P P' : Polynomial ℕ} (hP : ∀ y, (r y).length = P.eval y.length)
    (hP' : ∀ y, (r' y).length = P'.eval y.length)
    (hcirc : ∃ d : ℕ, ∀ m : ℕ, ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (anchoredLanguage.slice m)) ∧
      (evalPrefix C).length ≤ m ^ d + d) :
    ∃ c : ℕ, BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
      (phi q chk r r' c hchk hr hr'))) := by
  obtain ⟨d, hd⟩ := hcirc
  choose Cm hCm hCs using hd
  have hpb : Cslib.PolynomiallyBounded
      (fun n => ((P.eval n) ^ d + d) + ((P'.eval n) ^ d + d)) := by
    have h1 := Cslib.PolynomiallyBounded.polynomial_eval P
    have h2 := Cslib.PolynomiallyBounded.polynomial_eval P'
    exact ((h1.pow d).add (Cslib.PolynomiallyBounded.const d)).add
      ((h2.pow d).add (Cslib.PolynomiallyBounded.const d))
  obtain ⟨c, hc⟩ := exists_pow_add_bound hpb
  refine ⟨c, ?_⟩
  rw [realize_closeAll]
  intro v
  set x := v () with hx
  let w₁ := evalPrefix (Cm (P.eval x.length))
  let w₂ := evalPrefix (Cm (P'.eval x.length))
  rw [Formula.realize_iExs]
  refine ⟨fun _ => delimit w₁ ++ w₂, ?_⟩
  rw [Formula.realize_iAlls]
  intro i
  have hval : (fun a => Sum.elim (Sum.elim v fun _ => delimit w₁ ++ w₂) i a) =
      kptVal x (delimit w₁ ++ w₂) (i ()) := by
    funext a
    rcases a with (u | u) | u <;> rfl
  rw [hval, phi_realize]
  set z := i ()
  unfold psiOk
  rw [undelimit_delimit_append, dropDelimited_delimit_append]
  by_cases hyx : (undelimit z).length = x.length
  swap
  · simp [hyx]
  set y := undelimit z with hy
  have hry : (r y).length = P.eval x.length := by rw [hP, hyx]
  have hry' : (r' y).length = P'.eval x.length := by rw [hP', hyx]
  have he₁ := eval_evalPrefix_iff (Cm (P.eval x.length)) (hCm _) hry
  have he₂ := eval_evalPrefix_iff (Cm (P'.eval x.length)) (hCm _) hry'
  have hs₁ : (evalPrefix (Cm (P.eval x.length))).length ≤ x.length ^ c + c := by
    have := hCs (P.eval x.length); have := hc x.length; omega
  have hs₂ : (evalPrefix (Cm (P'.eval x.length))).length ≤ x.length ^ c + c := by
    have := hCs (P'.eval x.length); have := hc x.length; omega
  have hcons : evalCircuitWord (w₁ ++ r y) = true ∨ evalCircuitWord (w₂ ++ r' y) = true := by
    rw [he₁, he₂, ← hred, ← hred']
    exact em _
  have hc₁ : evalCircuitWord (w₁ ++ r y) = true →
      chk (r y, w₁, coins (q.eval (r y).length) (dropDelimited z)) = true := fun h =>
    chk_coins_of_complete hcomp _ (hCm _) hry (he₁.mp h) _
  have hc₂ : evalCircuitWord (w₂ ++ r' y) = true →
      chk (r' y, w₂, coins (q.eval (r' y).length) (dropDelimited z)) = true := fun h =>
    chk_coins_of_complete hcomp _ (hCm _) hry' (he₂.mp h) _
  simp only [hyx, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨⟨⟨hs₁, hs₂⟩, hcons⟩, ?_⟩, ?_⟩
  · by_cases h : evalCircuitWord (w₁ ++ r y) = true
    · exact Or.inr (hc₁ h)
    · exact Or.inl (by simpa using h)
  · by_cases h : evalCircuitWord (w₂ ++ r' y) = true
    · exact Or.inr (hc₂ h)
    · exact Or.inl (by simpa using h)

/-! ### The converse: truth of the sentence gives circuits -/

/-- A word accepted by a sound checker on every coin string (in the `coins` form) is in the
language. -/
theorem mem_of_chk_coins_all {q : Polynomial ℕ} {chk : BW × BW × BW → Bool}
    (hsound : ∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
      3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
        2 ^ q.eval y.length)
    {u w : BW} (hall : ∀ ρ : BW, chk (u, w, coins (q.eval u.length) ρ) = true) :
    u ∈ anchoredLanguage := by
  by_contra hu
  have h := hsound u hu w
  have hfull : #{ρ : Fin (q.eval u.length) → Bool | chk (u, w, List.ofFn ρ) = true} =
      2 ^ q.eval u.length := by
    rw [Finset.filter_true_of_mem]
    · simp
    · intro ρ _
      have := hall (List.ofFn ρ)
      rwa [coins_of_le (by simp), List.take_of_length_le (by simp)] at this
  rw [hfull] at h
  have : 0 < 2 ^ q.eval u.length := pow_pos (by norm_num) _
  omega

/-- **Converse of `pv_hypothesis_true_of_circuits`.** For a sound checker and reductions `r`, `r'`
of `A` and `Aᶜ` to `anchoredLanguage`: if the standard model satisfies `∀x ∃C ∀z phi(q, chk, r,
r', c)`, then for every input length `n` there are circuit codes `w₁`, `w₂` of length
`≤ n ^ c + c` such that `w₁ ++ r y` decides `y ∈ A` and `w₂ ++ r' y` decides `y ∉ A` for all `y`
of length `n`. -/
theorem circuits_of_phi_true {q : Polynomial ℕ} {chk : BW × BW × BW → Bool}
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool)
    (hsound : ∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
      3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
        2 ^ q.eval y.length)
    {A : Set BW} {r r' : BW → BW} (hr : ComputableInPolyTime r encBits encBits)
    (hr' : ComputableInPolyTime r' encBits encBits)
    (hred : ∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) (hred' : ∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage)
    {c : ℕ}
    (h : BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
      (phi q chk r r' c hchk hr hr')))) :
    ∀ n : ℕ, ∃ w₁ w₂ : BW, w₁.length ≤ n ^ c + c ∧ w₂.length ≤ n ^ c + c ∧
      (∀ y : BW, y.length = n → (y ∈ A ↔ evalCircuitWord (w₁ ++ r y) = true)) ∧
      (∀ y : BW, y.length = n → (y ∉ A ↔ evalCircuitWord (w₂ ++ r' y) = true)) := by
  intro n
  rw [realize_closeAll] at h
  set x : BW := List.replicate n false with hx
  have hxl : x.length = n := by simp [hx]
  have h1 := h (fun _ => x)
  rw [Formula.realize_iExs] at h1
  obtain ⟨i, hi⟩ := h1
  rw [Formula.realize_iAlls] at hi
  set C := i () with hC
  have hpsi : ∀ z : BW, psiOk q chk r r' c x C z = true := by
    intro z
    have := hi (fun _ => z)
    have hval : (fun a => Sum.elim (Sum.elim (fun _ => x) i) (fun _ => z) a) =
        kptVal x C z := by
      funext a
      rcases a with (u | u) | u <;> rfl
    rw [hval, phi_realize] at this
    exact this
  -- the clauses of `psiOk` for a fixed `y` of length `n` and coin string `ρ`
  have hcl : ∀ y : BW, y.length = n → ∀ ρ : BW,
      (undelimit C).length ≤ n ^ c + c ∧ (dropDelimited C).length ≤ n ^ c + c ∧
      (evalCircuitWord (undelimit C ++ r y) = true ∨
        evalCircuitWord (dropDelimited C ++ r' y) = true) ∧
      (evalCircuitWord (undelimit C ++ r y) = true →
        chk (r y, undelimit C, coins (q.eval (r y).length) ρ) = true) ∧
      (evalCircuitWord (dropDelimited C ++ r' y) = true →
        chk (r' y, dropDelimited C, coins (q.eval (r' y).length) ρ) = true) := by
    intro y hy ρ
    have h0 := hpsi (delimit y ++ ρ)
    unfold psiOk at h0
    rw [undelimit_delimit_append, dropDelimited_delimit_append] at h0
    have hyx : y.length = x.length := by rw [hy, hxl]
    simp only [hyx, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at h0
    rw [hxl] at h0
    obtain ⟨⟨⟨⟨hs₁, hs₂⟩, hcons⟩, hc₁⟩, hc₂⟩ := h0
    refine ⟨hs₁, hs₂, hcons, fun he => ?_, fun he => ?_⟩
    · rcases hc₁ with h' | h'
      · rw [he] at h'; exact absurd h' (by simp)
      · exact h'
    · rcases hc₂ with h' | h'
      · rw [he] at h'; exact absurd h' (by simp)
      · exact h'
  have hn : (List.replicate n false).length = n := by simp
  obtain ⟨hs₁, hs₂, -⟩ := hcl _ hn []
  refine ⟨undelimit C, dropDelimited C, hs₁, hs₂, fun y hy => ?_, fun y hy => ?_⟩
  · have hmem₁ : evalCircuitWord (undelimit C ++ r y) = true → r y ∈ anchoredLanguage :=
      fun he => mem_of_chk_coins_all hsound fun ρ => (hcl y hy ρ).2.2.2.1 he
    have hmem₂ : evalCircuitWord (dropDelimited C ++ r' y) = true → r' y ∈ anchoredLanguage :=
      fun he => mem_of_chk_coins_all hsound fun ρ => (hcl y hy ρ).2.2.2.2 he
    constructor
    · intro hyA
      rcases (hcl y hy []).2.2.1 with he | he
      · exact he
      · exact absurd ((hred' y).mpr (hmem₂ he)) (not_not.mpr hyA)
    · intro he
      exact (hred y).mpr (hmem₁ he)
  · have hmem₁ : evalCircuitWord (undelimit C ++ r y) = true → r y ∈ anchoredLanguage :=
      fun he => mem_of_chk_coins_all hsound fun ρ => (hcl y hy ρ).2.2.2.1 he
    have hmem₂ : evalCircuitWord (dropDelimited C ++ r' y) = true → r' y ∈ anchoredLanguage :=
      fun he => mem_of_chk_coins_all hsound fun ρ => (hcl y hy ρ).2.2.2.2 he
    constructor
    · intro hyA
      rcases (hcl y hy []).2.2.1 with he | he
      · exact absurd ((hred y).mpr (hmem₁ he)) hyA
      · exact he
    · intro he
      exact (hred' y).mpr (hmem₂ he)

/-! ### From P/poly -/

/-- `anchoredLanguage ∈ P/poly` gives circuits with codes of length `≤ m ^ d + d`. -/
theorem circuits_of_mem_PPoly (h : anchoredLanguage ∈ PPoly) :
    ∃ d : ℕ, ∀ m : ℕ, ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (anchoredLanguage.slice m)) ∧
      (evalPrefix C).length ≤ m ^ d + d := by
  obtain ⟨C, p, hp, hC⟩ := mem_PPoly_iff_exists_circuits.mp h
  have hpb : Cslib.PolynomiallyBounded
      (fun n => 124 * (p n + 1) * (Nat.log 2 (n + p n + 1) + 1)) := by
    have hn := Cslib.PolynomiallyBounded.id
    exact ((Cslib.PolynomiallyBounded.const 124).mul (hp.add (Cslib.PolynomiallyBounded.const 1))).mul
      ((Cslib.PolynomiallyBounded.log 2 ((hn.add hp).add (Cslib.PolynomiallyBounded.const 1))).add
        (Cslib.PolynomiallyBounded.const 1))
  obtain ⟨d, hd⟩ := exists_pow_add_bound hpb
  refine ⟨d, fun m => ⟨C m, (hC m).2, ?_⟩⟩
  refine (length_evalPrefix_le (C m)).trans (le_trans ?_ (hd m))
  have hs := (hC m).1
  have hlog : Nat.log 2 (m + (C m).size + 1) ≤ Nat.log 2 (m + p m + 1) :=
    Nat.log_mono_right (by omega)
  gcongr

/-! ### Combined statement -/

/-- **Stage 3, final form.** There is a polynomial-time checker (`q`, `chk`) for the
`PSPACE`-hard `anchoredLanguage`, with perfect completeness and soundness error `≤ 1/3` (both
stated, exactly as in frontier's `exists_checker_anchoredLanguage`), such that every `A ∈ PSPACE`
has length-regular polynomial-time reductions `r`, `r'` (of `A` and `Aᶜ`) for which
* (converse) if the sentence `∀x ∃C ∀z phi(q, chk, r, r', c)` is true in the standard model, then
  for every `n` there are circuit codes of length `≤ n ^ c + c` deciding `A` and `Aᶜ` at length `n`,
* (truth) if `anchoredLanguage` has small circuits — in particular if it is in `P/poly` — then for
  some `c` the sentence `∀x ∃C ∀z phi(q, chk, r, r', c)` is true in the standard model, and
* (witnessing) for every `c`, if that sentence is a semantic consequence of `pvTrue`
  (`Theory.ModelsBoundedFormula pvTrue`; this is not derivability in PV₁ or any other proof
  system), then `A ∈ BPP`. -/
theorem pspace_bridge_final :
    ∃ (q : Polynomial ℕ) (chk : BW × BW × BW → Bool)
      (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool),
      (∀ (y : List Bool) (C : Circuit signature y.length 1),
        C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
        y ∈ anchoredLanguage →
        ∀ ρ : Fin (q.eval y.length) → Bool, chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
      (∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
        3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
          2 ^ q.eval y.length) ∧
      ∀ A : Set BW, A ∈ PSPACE encBits →
        ∃ (r r' : BW → BW) (P P' : Polynomial ℕ) (hr : ComputableInPolyTime r encBits encBits)
          (hr' : ComputableInPolyTime r' encBits encBits),
          (∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) ∧ (∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage) ∧
          (∀ y, (r y).length = P.eval y.length) ∧ (∀ y, (r' y).length = P'.eval y.length) ∧
          (∀ c : ℕ, BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
              (phi q chk r r' c hchk hr hr'))) →
            ∀ n : ℕ, ∃ w₁ w₂ : BW, w₁.length ≤ n ^ c + c ∧ w₂.length ≤ n ^ c + c ∧
              (∀ y : BW, y.length = n → (y ∈ A ↔ evalCircuitWord (w₁ ++ r y) = true)) ∧
              (∀ y : BW, y.length = n → (y ∉ A ↔ evalCircuitWord (w₂ ++ r' y) = true))) ∧
          ((∃ d : ℕ, ∀ m : ℕ, ∃ C : Circuit signature m 1,
              C.Computes interpretation (single (anchoredLanguage.slice m)) ∧
              (evalPrefix C).length ≤ m ^ d + d) →
            ∃ c : ℕ, BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
              (phi q chk r r' c hchk hr hr')))) ∧
          (anchoredLanguage ∈ PPoly →
            ∃ c : ℕ, BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
              (phi q chk r r' c hchk hr hr')))) ∧
          ∀ c : ℕ, Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
            (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (phi q chk r r' c hchk hr hr')))) →
          A ∈ BPP encBits := by
  obtain ⟨q, chk, hchk, hcomp, hsound, hmain⟩ := bpp_of_pv_proves_circuits_pspace_regular
  refine ⟨q, chk, hchk, hcomp, hsound, fun A hA => ?_⟩
  obtain ⟨r, r', P, P', hr, hr', hred, hred', hP, hP', hbpp⟩ := hmain A hA
  have htrue := fun hcirc =>
    pv_hypothesis_true_of_circuits hchk hcomp hr hr' hred hred' hP hP' hcirc
  exact ⟨r, r', P, P', hr, hr', hred, hred', hP, hP',
    fun c h => circuits_of_phi_true hchk hsound hr hr' hred hred' h, htrue,
    fun h => htrue (circuits_of_mem_PPoly h), hbpp⟩

end PspaceBridge.Stage3
