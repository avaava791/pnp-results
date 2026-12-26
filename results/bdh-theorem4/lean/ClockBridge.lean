/-
  The clock comparison is for the existing one-tape machine and inputs.
  No simulation of a multitape machine or reduction from NP is assumed.
-/
import BDHOrdinal

namespace PNPProvability.ClockBridge
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic TM Filter
open scoped Classical

/-- The eventual-power growth condition of CSLib's PolynomiallyBounded.
Kept local because this project uses Lean 4.34.0. -/
def Poly (t : ℕ → ℕ) : Prop := ∃ d : ℕ, t ≤ᶠ[atTop] (· ^ d)

noncomputable def answer (N : ℕ) : ℕ := if Satisfiable (cnf2 N) then 1 else 0

def WithinPoly : Prop :=
  ∃ (T : Table) (t : ℕ → ℕ), Poly t ∧
    ∀ N, run T (t (Nat.size N)) (inputTape N) = some (answer N)

def fuel (e n : ℕ) := n ^ e + e

/-- The additive constant also covers n = 0 and n = 1. -/
theorem clock_cofinal {t : ℕ → ℕ} (h : Poly t) : ∃ e, ∀ n, t n ≤ fuel e n := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp hd
  let C := (Finset.range (M + 1)).sup t
  refine ⟨d + C, fun n ↦ ?_⟩
  by_cases hn : n ≤ M
  · have ht : t n ≤ C := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    exact ht.trans ((Nat.le_add_left C d).trans (Nat.le_add_left _ _))
  · exact (hM n (by omega)).trans
      ((Nat.pow_le_pow_right (by omega : n > 0) (Nat.le_add_right d C)).trans
        (Nat.le_add_right _ _))

theorem fuel_poly (e : ℕ) : Poly (fuel e) := by
  refine ⟨e+1, eventually_atTop.mpr ⟨e+1, fun n hn ↦ ?_⟩⟩
  have ht : e ≤ n^e * e := by
    simpa only [one_mul] using
      (Nat.mul_le_mul_right e (Nat.one_le_pow e n (by omega : 0 < n)))
  calc fuel e n ≤ n^e + n^e * e := Nat.add_le_add_left ht _
       _ = n^e * (e+1) := by rw [Nat.mul_succ, Nat.add_comm]
       _ ≤ n^(e+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hn

/-- Reused from the earlier ShortClock.lean, in this namespace. -/
theorem run_mono {T : Table} {t u q : ℕ} {l : List ℕ}
    (h : run T t l = some q) (h' : t ≤ u) : run T u l = some q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h'
  let c := (stepD T)^[t] (0, [], l)
  have hs : step T c = none := by
    change Option.casesOn (step T c) (some c.1) (fun _ => (none : Option ℕ)) = some q at h
    cases he : step T c with
    | none => rfl
    | some _ => rw [he] at h; contradiction
  have hx : stepD T c = c := by simp [stepD,hs]
  have hh := Function.iterate_fixed hx d
  unfold run
  rw [Nat.add_comm, Function.iterate_add_apply]
  change Option.casesOn (step T ((stepD T)^[d] c)) (some ((stepD T)^[d] c).1)
    (fun _ => (none : Option ℕ)) = some q
  rw [hh]
  exact h

theorem correct_iff_poly : CorrectMachine ↔ WithinPoly := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨Denumerable.ofNat Table m.unpair.1, fuel m.unpair.2, fuel_poly _, fun N ↦ ?_⟩
    exact not_not.mp (h N)
  · rintro ⟨T,t,ht,hw⟩
    obtain ⟨e,he⟩ := clock_cofinal ht
    refine ⟨Nat.pair (Encodable.encode T) e, fun N ↦ ?_⟩
    change ¬ (clockedRun _ N ≠ some (answer N))
    apply not_not.mpr
    rw [clockedRun, Nat.unpair_pair, Denumerable.ofNat_encode]
    exact run_mono (hw N) (he _)

/-- Changing to arbitrary polynomial bounds on the positive branch. -/
theorem actual_decision :
    DecidedHere ↔ WithinPoly ∨
    ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
      ∃ N, Nat.size N ≤ WainerPA.level a k ∧ ErrSAT2 m N :=
  or_congr (positive_iff.trans correct_iff_poly) epsilon_iff

/-- Increasing an exponent never hurts, including at input size zero. -/
theorem fuel_mono {a b : ℕ} (hab : a ≤ b) (n : ℕ) : fuel a n ≤ fuel b n := by
  by_cases hn : n = 0
  · subst n
    cases a <;> cases b <;> simp [fuel] at *; omega
  exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hab) hab

/-- If a row of E maps its errors into a row of E', composing the bound
with a primitive recursive change of indices preserves BDHCondition. -/
theorem reindex {E E' : ℕ → ℕ → Prop} (r : ℕ → ℕ) (hr : Primrec r)
    (h : ∀ m N, E (r m) N → E' m N) : BDHCondition E → BDHCondition E' := by
  rw [pointwise_iff, pointwise_iff]
  rintro ⟨f,hf,hb⟩
  have hr' : Primrec (fun v : List.Vector ℕ 1 ↦ r (v.get 0)) :=
    hr.comp (Primrec.vector_get.comp .id (.const 0))
  have g : PT (fun v ↦ r (v 0)) := by
    simpa [PT, List.Vector.get_ofFn] using
      (provablyTotal_of_primrec hr').mono (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  refine ⟨fun v ↦ f ![r (v 0)], ?_, fun m ↦ ?_⟩
  · have hc := hf.comp (h := fun _ ↦ fun v : Fin 1 → ℕ ↦ r (v 0)) (fun _ ↦ g)
    have he : (fun v : Fin 1 → ℕ ↦ f (fun _ : Fin 1 ↦ r (v 0))) =
        (fun v : Fin 1 → ℕ ↦ f ![r (v 0)]) := by
      funext v
      exact congrArg f (fin1_eq (fun _ ↦ r (v 0)))
    exact he ▸ hc
  · obtain ⟨N,hN,he⟩ := hb (r m)
    exact ⟨N,hN,h m N he⟩

/-- Same machine tables and timeout convention. The exponent is precisely
the binary length of the full index, replacing its second unpaired field. -/
def logIndex (m : ℕ) := Nat.pair m.unpair.1 m.size
def inflate (m : ℕ) := Nat.pair m.unpair.1 (2^m.unpair.2)
def LogError (m N : ℕ) : Prop := ErrSAT2 (logIndex m) N

theorem logIndex_pr : Primrec logIndex :=
  Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair) primrec_size

theorem inflate_pr : Primrec inflate :=
  Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (primrec_pow.comp (.const 2) (Primrec.snd.comp Primrec.unpair))

theorem log_error_pr : PrimrecPred (fun p : ℕ × ℕ ↦ LogError p.1 p.2) :=
  (errSAT2_primrec.comp (Primrec.pair (logIndex_pr.comp .fst) .snd)).of_eq
    (fun _ ↦ Iff.rfl)

theorem inflated_dominates (m : ℕ) : m.unpair.2 ≤ (inflate m).size :=
  Nat.le_of_lt (Nat.lt_size.mpr (Nat.right_le_pair _ _))

theorem inflated_error (m N : ℕ) : LogError (inflate m) N → ErrSAT2 m N := by
  intro h
  apply Classical.byContradiction
  intro hn
  apply h
  have hok : clockedRun m N = some (answer N) := not_not.mp hn
  have hh := run_mono (T := Denumerable.ofNat Table m.unpair.1)
    (l := inputTape N) (t := fuel m.unpair.2 N.size) (q := answer N)
    hok (fuel_mono (inflated_dominates m) N.size)
  change clockedRun (logIndex (inflate m)) N = some (answer N)
  simpa only [clockedRun, logIndex, inflate, Nat.unpair_pair, fuel] using hh

theorem correct_log_iff : (∃ m, ∀ N, ¬ LogError m N) ↔ CorrectMachine := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨logIndex m,h⟩
  · rintro ⟨m,h⟩
    exact ⟨inflate m, fun N e ↦ h N (inflated_error m N e)⟩

theorem condition_log_iff : BDHCondition LogError ↔ BDHCondition ErrSAT2 :=
  ⟨reindex inflate inflate_pr inflated_error, reindex logIndex logIndex_pr (fun _ _ h ↦ h)⟩

theorem negative_log_iff :
    PA1Provable (sentenceDOf LogError log_error_pr) ↔ PA1Provable sentenceD :=
  (bdh_b_of _ _).trans (condition_log_iff.trans bdh_b.symm)

theorem positive_log_iff :
    PA1Provable (sentenceAOf LogError log_error_pr) ↔ PA1Provable sentenceA := by
  constructor
  · intro h
    exact bdh_a (correct_log_iff.mp ((models_sentenceAOf_iff _ _).mp h.sound))
  · intro h
    exact bdh_a_of _ _ (correct_log_iff.mpr (models_sentenceA_iff.mp h.sound))

theorem length_log_iff : LengthBound LogError ↔ LengthBound ErrSAT2 :=
  (lengthBound_iff_condition _).trans
    (condition_log_iff.trans (lengthBound_iff_condition _).symm)

end PNPProvability.ClockBridge
