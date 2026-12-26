/-
  Ben-David–Halevi (1992, Technion TR 714), Theorem 4, over Foundation's Peano arithmetic.

  `PA₁ ⊢ φ` means: there is a finite list `Γ` of Π₁ sentences, each true in ℕ, with
  `𝗣𝗔 ⊢ ⋀Γ 🡒 φ` (Foundation's PA, Foundation's provability `⊢`).

  This file proves the theorem for any primitive recursive error relation `Err m N`
  ("machine `m` errs on input `N`"); `BDHMain.lean` instantiates it with `ErrSAT2`
  (`BDHEncoding.lean`), the corrected form of `ErrSAT` (`BDHCore`).  It proves

  * (a) `bdh_a_of` : if `A = ∃m ∀N ¬Err(m,N)` is true then `PA₁ ⊢ A`;
  * (b) `bdh_b_of` : `PA₁ ⊢ D` (`D = ∀m ∃N Err(m,N)`) iff there is a Σ₁ formula `θ(b,k)` with
        `𝗣𝗔 ⊢ ∀k ∃b θ` such that `θ(b,k)` true in ℕ implies that every machine `m ≤ k` errs on
        some input `N ≤ b`;
  * (c) `bdh_c_of` : `PA₁` decides the question iff `A` is true or the condition of (b) holds.

  The sentences `A` and `D` are built from a Σ₁ formula `errSigma` for `Err` whose
  characteristic function is `𝗜𝚺₁`-provably total (Parsons, via AlphaCentauri).  For an
  arbitrary Σ₁ definition (such as `errSATDef`, whose code is chosen by `Classical.epsilon`)
  parts (a) and (b, ⇒) still hold, and `PA₁ ⊢ ∀m∃N E` implies `PA₁ ⊢ D`
  (`pa1Provable_D_of_any_definition`); the converse is not claimed.
-/
import BDHCore
import AlphaCentauri.ProvablyTotal.Parsons

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## `PA₁` -/

/-- `σ` is a Π₁ sentence that is true in the standard model. -/
def TruePi1 (σ : Sentence ℒₒᵣ) : Prop :=
  Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚷 1 σ ∧ ℕ↓[ℒₒᵣ] ⊧ σ

/-- `PA₁ ⊢ φ`: `PA` proves `φ` from finitely many true Π₁ sentences. -/
def PA1Provable (φ : Sentence ℒₒᵣ) : Prop :=
  ∃ Γ : List (Sentence ℒₒᵣ), (∀ σ ∈ Γ, TruePi1 σ) ∧ 𝗣𝗔 ⊢ (⋀Γ 🡒 φ)

lemma pa1Provable_iff {φ : Sentence ℒₒᵣ} :
    PA1Provable φ ↔ ∃ π : Sentence ℒₒᵣ, TruePi1 π ∧ 𝗣𝗔 ⊢ (π 🡒 φ) := by
  constructor
  · rintro ⟨Γ, hΓ, h⟩
    refine ⟨⋀Γ, ⟨?_, ?_⟩, h⟩
    · exact Bounding.Hierarchy.list_conj₂_iff.mpr fun σ hσ ↦ (hΓ σ hσ).1
    · have : ∀ σ ∈ Γ, ℕ↓[ℒₒᵣ] ⊧ σ := fun σ hσ ↦ (hΓ σ hσ).2
      simpa [models_iff] using this
  · rintro ⟨π, hπ, h⟩
    exact ⟨[π], by simpa using hπ, by simpa using h⟩

/-- `PA₁` is sound for the standard model. -/
lemma PA1Provable.sound {φ : Sentence ℒₒᵣ} (h : PA1Provable φ) : ℕ↓[ℒₒᵣ] ⊧ φ := by
  obtain ⟨π, ⟨-, hπ⟩, h⟩ := pa1Provable_iff.mp h
  have := models_of_provable (inferInstance : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔) h
  simp [models_iff] at this hπ ⊢
  exact this hπ

/-- Every theorem of `PA` is a theorem of `PA₁`. -/
lemma PA1Provable.of_pa {φ : Sentence ℒₒᵣ} (h : 𝗣𝗔 ⊢ φ) : PA1Provable φ :=
  ⟨[], by simp, by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    have := models_of_provable (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) h
    simp [models_iff] at this ⊢
    exact this⟩

/-! ## Induction in models of `PA` for an arbitrary formula -/

section PAModel

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma model_succ_induction (φ : Semisentence ℒₒᵣ 1)
    (zero : V ⊧/![0] φ) (succ : ∀ x : V, V ⊧/![x] φ → V ⊧/![x + 1] φ) :
    ∀ x : V, V ⊧/![x] φ := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hP : ∃ e : ℕ → V, ∃ ψ : ArithmeticSemiformula ℕ 1,
      (Set.univ : ArithmeticSemiformula ℕ 1 → Prop) ψ ∧
      ∀ x : V, V ⊧/![x] φ ↔ ψ.Eval ![x] e := by
    refine ⟨fun _ ↦ 0, Rew.emb ▹ φ, trivial, ?_⟩
    intro x
    simp [Semiformula.eval_emb]
  refine InductionScheme.succ_induction (C := Set.univ) hP ?_ ?_
  · exact zero
  · exact succ

end PAModel

/-! ## The abstract theorem for a Σ₁ error formula -/

section Abstract

/-- The condition on the right-hand side of Theorem 4 (b), for a relation `Err m N`
("machine `m` errs on input `N`").  Variable convention for `θ`: `#0 = b`, `#1 = k`,
as in `GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing`. -/
def BDHCondition (Err : ℕ → ℕ → Prop) : Prop :=
  ∃ θ : Semisentence ℒₒᵣ 2, Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 θ ∧
    𝗣𝗔 ⊢ (∀¹ ∃¹ θ : Sentence ℒₒᵣ) ∧
    ∀ k b : ℕ, ℕ ⊧/![b, k] θ → ∀ m ≤ k, ∃ N ≤ b, Err m N

/-- Sanity: the condition is not vacuous; it implies that every machine errs somewhere. -/
lemma BDHCondition.forall_exists {Err : ℕ → ℕ → Prop} (h : BDHCondition Err) :
    ∀ m, ∃ N, Err m N := by
  obtain ⟨θ, -, htot, hsound⟩ := h
  have hT := models_of_provable (inferInstance : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔) htot
  simp [models_iff] at hT
  intro m
  obtain ⟨b, hb⟩ := hT m
  obtain ⟨N, -, hN⟩ := hsound m b hb m le_rfl
  exact ⟨N, hN⟩

variable (E : Semisentence ℒₒᵣ 2)

/-- `θ(b,k) := ¬π ∨ ∀ m ≤ k, ∃ N ≤ b, E(N,m)`. -/
def guardFormula (π : Sentence ℒₒᵣ) : Semisentence ℒₒᵣ 2 :=
  “b k. ¬!π ∨ ∀ m <⁺ k, ∃ N <⁺ b, !E N m”

open PeanoMinus in
/-- Collection-type step: in a model of `PA` where `∀m ∃N E(N,m)` holds, for every `k` there
is `b` with `∀ m ≤ k, ∃ N ≤ b, E(N,m)`.  Proved by induction on `k`. -/
lemma model_bound_of_forall_exists {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hD : ∀ m : V, ∃ N : V, V ⊧/![N, m] E) :
    ∀ k : V, ∃ b : V, ∀ m < k + 1, ∃ N < b + 1, V ⊧/![N, m] E := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let φ : Semisentence ℒₒᵣ 1 := “k. ∃ b, ∀ m <⁺ k, ∃ N <⁺ b, !E N m”
  have hφ : ∀ k : V, V ⊧/![k] φ ↔ ∃ b : V, ∀ m < k + 1, ∃ N < b + 1, V ⊧/![N, m] E := by
    intro k
    simp [φ, Semiformula.eval_ballLTSucc, Semiformula.eval_bexsLTSucc, Semiterm.val_bvar]
  intro k
  refine (hφ k).mp (model_succ_induction φ ?_ ?_ k)
  · rw [hφ]
    obtain ⟨N, hN⟩ := hD 0
    refine ⟨N, fun m hm ↦ ⟨N, lt_succ_iff_le.mpr le_rfl, ?_⟩⟩
    have : m = 0 := by simpa using hm
    subst this
    exact hN
  · intro x hx
    rw [hφ] at hx ⊢
    obtain ⟨b, hb⟩ := hx
    obtain ⟨N₁, hN₁⟩ := hD (x + 1)
    refine ⟨max b N₁, fun m hm ↦ ?_⟩
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hm) with hm | rfl
    · obtain ⟨N, hN, hE⟩ := hb m hm
      exact ⟨N, lt_succ_iff_le.mpr ((lt_succ_iff_le.mp hN).trans (le_max_left _ _)), hE⟩
    · exact ⟨N₁, lt_succ_iff_le.mpr (le_max_right _ _), hN₁⟩

/-- (b, ⇒) for an arbitrary Σ₁ formula `E`. -/
theorem condition_of_pa1Provable (hE : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 E) (Err : ℕ → ℕ → Prop)
    (hdef : ∀ N m : ℕ, ℕ ⊧/![N, m] E ↔ Err m N)
    (h : PA1Provable (∀¹ ∃¹ E)) : BDHCondition Err := by
  obtain ⟨π, ⟨hπH, hπℕ⟩, hPA⟩ := pa1Provable_iff.mp h
  refine ⟨guardFormula E π, ?_, ?_, ?_⟩
  · simp [guardFormula, hπH, hE]
  · refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    have hImp := models_of_provable (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) hPA
    rw [models_iff, LogicalConnective.HomClass.map_imply] at hImp
    rw [models_iff]
    simp [guardFormula, Semiformula.eval_ballLTSucc, Semiformula.eval_bexsLTSucc]
    intro k
    by_cases hV : Semiformula.Realize V π
    · have hD : ∀ m : V, ∃ N : V, V ⊧/![N, m] E := by simpa using hImp hV
      obtain ⟨b, hb⟩ := model_bound_of_forall_exists E hD k
      exact ⟨b, Or.inr fun m hm ↦ by simpa using hb m hm⟩
    · exact ⟨0, Or.inl hV⟩
  · intro k b hθ m hm
    have hπ' : Semiformula.Realize ℕ π := by simpa [models_iff] using hπℕ
    simp [guardFormula, Semiformula.eval_ballLTSucc, Semiformula.eval_bexsLTSucc, hπ'] at hθ
    obtain ⟨N, hN, hEN⟩ := hθ m (Nat.lt_succ_of_le hm)
    exact ⟨N, Nat.le_of_lt_succ hN, (hdef N m).mp (by simpa using hEN)⟩

/-- `π(…) := ∀k ∀b, ¬θ(b,k) ∨ ∃ N ≤ b, E'(N,k)`. -/
def coverFormula (θ E' : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ k, ∀ b, ¬!θ b k ∨ ∃ N <⁺ b, !E' N k”

/-- (b, ⇐) for a Σ₁ formula `E` that is `PA`-provably implied by a Π₁ formula `E'` which agrees
with it in ℕ (`E` is "PA-provably Δ₁ from above"). -/
theorem pa1Provable_of_condition (Err : ℕ → ℕ → Prop)
    (hdef : ∀ N m : ℕ, ℕ ⊧/![N, m] E ↔ Err m N)
    (E' : Semisentence ℒₒᵣ 2) (hE' : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚷 1 E')
    (hE'nat : ∀ N m : ℕ, ℕ ⊧/![N, m] E → ℕ ⊧/![N, m] E')
    (hE'E : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (N m : V),
      V ⊧/![N, m] E' → V ⊧/![N, m] E)
    (hc : BDHCondition Err) : PA1Provable (∀¹ ∃¹ E) := by
  obtain ⟨θ, hθ, htot, hsound⟩ := hc
  refine pa1Provable_iff.mpr ⟨coverFormula θ E', ⟨?_, ?_⟩, ?_⟩
  · simp [coverFormula, hθ, hE']
  · simp only [models_iff]
    simp [coverFormula, Semiformula.eval_bexsLTSucc]
    intro k b
    by_cases hk : ℕ ⊧/![b, k] θ
    · obtain ⟨N, hN, hErr⟩ := hsound k b hk k le_rfl
      refine Or.inr ⟨N, Nat.lt_succ_of_le hN, ?_⟩
      simpa using hE'nat N k ((hdef N k).mpr hErr)
    · exact Or.inl (by simpa using hk)
  · refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    have hT := models_of_provable (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) htot
    simp [models_iff] at hT
    rw [models_iff]
    simp [coverFormula, Semiformula.eval_bexsLTSucc]
    intro hcov m
    obtain ⟨b, hb⟩ : ∃ b : V, V ⊧/![b, m] θ := by simpa using hT m
    rcases hcov m b with hnb | ⟨N, -, hN⟩
    · exact absurd (by simpa using hb) hnb
    · exact ⟨N, hE'E V N m (by simpa using hN)⟩

/-- (a) for an arbitrary Σ₁ formula `E`: if `∃m ∀N ¬E(N,m)` is true, `PA₁` proves it. -/
theorem pa1Provable_exists_forall_not (hE : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 E)
    (Err : ℕ → ℕ → Prop)
    (hdef : ∀ N m : ℕ, ℕ ⊧/![N, m] E ↔ Err m N)
    (h : ∃ m, ∀ N, ¬ Err m N) : PA1Provable (∃¹ ∀¹ ∼E) := by
  obtain ⟨a, ha⟩ := h
  refine pa1Provable_iff.mpr ⟨“∀ N, ¬!E N ↑a”, ⟨?_, ?_⟩, ?_⟩
  · simp [hE]
  · simp only [models_iff]
    simp
    intro N
    have := ha N
    rw [← hdef] at this
    simpa using this
  · refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    simp only [models_iff]
    simp
    intro h
    exact ⟨_, h⟩

end Abstract

/-! ## Σ₁/Π₁ definitions of a primitive recursive error relation

For a primitive recursive `Err`, Parsons' theorem (AlphaCentauri) gives a Σ₁ graph `G(y,N,m)` of
the characteristic function whose totality `𝗜𝚺₁` proves.  From it we get a Σ₁ form
`G(1,N,m)` and a Π₁ form `∀y (G(y,N,m) → y = 1)`, equivalent in ℕ and `PA`-provably related. -/

section OfPrimrec

variable (Err : ℕ → ℕ → Prop) (hErr : PrimrecPred fun p : ℕ × ℕ ↦ Err p.1 p.2)

open Classical in
/-- The characteristic function of `Err`, as a function of `![N, m]`. -/
noncomputable def errChar (v : List.Vector ℕ 2) : ℕ :=
  if Err (v.get 1) (v.get 0) then 1 else 0

lemma primrec_swap2 : Primrec fun v : List.Vector ℕ 2 ↦ (v.get 1, v.get 0) :=
  Primrec.pair (Primrec.vector_get.comp Primrec.id (Primrec.const 1))
    (Primrec.vector_get.comp Primrec.id (Primrec.const 0))

include hErr in
lemma errChar_primrec : Primrec (errChar Err) := by
  classical
  have h : PrimrecPred fun v : List.Vector ℕ 2 ↦ Err (v.get 1) (v.get 0) :=
    PrimrecPred.comp (p := fun x : ℕ × ℕ ↦ Err x.1 x.2)
      (f := fun v : List.Vector ℕ 2 ↦ (v.get 1, v.get 0)) hErr primrec_swap2
  exact (Primrec.ite h (Primrec.const 1) (Primrec.const 0)).of_eq fun v ↦ by
    unfold errChar; congr

include hErr in
lemma errChar_provablyFunctional :
    ArithmeticTheory.ProvablyFunctional 𝗜𝚺₁ (fun v : Fin 2 → ℕ ↦ errChar Err (.ofFn v)) :=
  provablyFunctional_of_primrec (errChar_primrec Err hErr)

/-- A Σ₁ graph `G(y, N, m)` of `errChar Err`, `𝗜𝚺₁`-provably total and functional. -/
noncomputable def errGraph : 𝚺ᴬ₁.Semisentence 3 := (errChar_provablyFunctional Err hErr).choose

lemma errGraph_spec :
    ArithmeticTheory.ProvablyFunctionalVia 𝗜𝚺₁
      (fun v : Fin 2 → ℕ ↦ errChar Err (.ofFn v)) (errGraph Err hErr) :=
  (errChar_provablyFunctional Err hErr).choose_spec

open Classical in
lemma errGraph_nat (y N m : ℕ) :
    ℕ ⊧/![y, N, m] (errGraph Err hErr).val ↔ y = if Err m N then 1 else 0 := by
  have := (errGraph_spec Err hErr).toProvablyTotalVia.graph_iff (v := ![y, N, m])
  have h0 : (List.Vector.ofFn fun x : Fin 2 ↦ (![y, N, m] : Fin 3 → ℕ) x.succ).get 0 = N := by
    rw [List.Vector.get_ofFn]; rfl
  have h1 : (List.Vector.ofFn fun x : Fin 2 ↦ (![y, N, m] : Fin 3 → ℕ) x.succ).get 1 = m := by
    rw [List.Vector.get_ofFn]; rfl
  rw [this]
  simp only [errChar, h0, h1, Matrix.cons_val_zero]

/-- `Err m N` as a Σ₁ formula (`#0 = N`, `#1 = m`): `G(1, N, m)`. -/
noncomputable def errSigma : Semisentence ℒₒᵣ 2 := “N m. !(errGraph Err hErr).val 1 N m”

/-- `Err m N` as a Π₁ formula: `∀ y, G(y, N, m) → y = 1`. -/
noncomputable def errPi : Semisentence ℒₒᵣ 2 :=
  “N m. ∀ y, !(errGraph Err hErr).val y N m → y = 1”

lemma errSigma_sigma1 : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 (errSigma Err hErr) := by
  unfold errSigma
  exact Bounding.Hierarchy.rew _ (errGraph Err hErr).sigma_prop

lemma errPi_pi1 : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚷 1 (errPi Err hErr) := by
  unfold errPi
  have := (errGraph Err hErr).sigma_prop
  simp [this]

lemma errSigma_spec (N m : ℕ) : ℕ ⊧/![N, m] (errSigma Err hErr) ↔ Err m N := by
  have := errGraph_nat Err hErr 1 N m
  simp [errSigma, Semiformula.eval_substs] at this ⊢
  by_cases h : Err m N <;> simp_all

lemma errPi_spec (N m : ℕ) : ℕ ⊧/![N, m] (errPi Err hErr) ↔ Err m N := by
  simp [errPi, Semiformula.eval_substs, errGraph_nat]

set_option maxRecDepth 8000 in
lemma errPi_imp_errSigma (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (N m : V)
    (h : V ⊧/![N, m] (errPi Err hErr)) : V ⊧/![N, m] (errSigma Err hErr) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  obtain ⟨y, hy⟩ := (errGraph_spec Err hErr).toProvablyTotalVia.models V ![N, m]
  simp [errPi] at h
  simp [errSigma]
  have hy1 : y = 1 := h y hy
  subst hy1
  exact hy

/-! ### Theorem 4 for a primitive recursive error relation -/

/-- `D` ("every machine errs somewhere"): `∀m ∃N Err(m,N)`. -/
noncomputable def sentenceDOf : Sentence ℒₒᵣ := ∀¹ ∃¹ (errSigma Err hErr)

/-- `A` ("some machine never errs"): `∃m ∀N ¬Err(m,N)`. -/
noncomputable def sentenceAOf : Sentence ℒₒᵣ := ∃¹ ∀¹ ∼(errSigma Err hErr)

lemma models_sentenceDOf_iff : ℕ↓[ℒₒᵣ] ⊧ sentenceDOf Err hErr ↔ ∀ m, ∃ N, Err m N := by
  simp [sentenceDOf, models_iff, ← errSigma_spec Err hErr]

lemma models_sentenceAOf_iff : ℕ↓[ℒₒᵣ] ⊧ sentenceAOf Err hErr ↔ ∃ m, ∀ N, ¬ Err m N := by
  simp [sentenceAOf, models_iff, ← errSigma_spec Err hErr]

/-- Theorem 4 (a). -/
theorem bdh_a_of (h : ∃ m, ∀ N, ¬ Err m N) : PA1Provable (sentenceAOf Err hErr) :=
  pa1Provable_exists_forall_not _ (errSigma_sigma1 Err hErr) Err (errSigma_spec Err hErr) h

/-- Theorem 4 (b). -/
theorem bdh_b_of : PA1Provable (sentenceDOf Err hErr) ↔ BDHCondition Err :=
  ⟨condition_of_pa1Provable _ (errSigma_sigma1 Err hErr) Err (errSigma_spec Err hErr),
   pa1Provable_of_condition _ Err (errSigma_spec Err hErr) (errPi Err hErr) (errPi_pi1 Err hErr)
     (fun N m h ↦ (errPi_spec Err hErr N m).mpr ((errSigma_spec Err hErr N m).mp h))
     (errPi_imp_errSigma Err hErr)⟩

/-- Theorem 4 (c). -/
theorem bdh_c_of :
    (PA1Provable (sentenceAOf Err hErr) ∨ PA1Provable (sentenceDOf Err hErr)) ↔
      (∃ m, ∀ N, ¬ Err m N) ∨ BDHCondition Err := by
  rw [bdh_b_of]
  constructor
  · rintro (h | h)
    · exact Or.inl ((models_sentenceAOf_iff Err hErr).mp h.sound)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (bdh_a_of Err hErr h)
    · exact Or.inr h

/-- `PA₁` does not prove both (it is sound). -/
theorem not_both_of : ¬ (PA1Provable (sentenceAOf Err hErr) ∧ PA1Provable (sentenceDOf Err hErr)) := by
  rintro ⟨hA, hD⟩
  obtain ⟨m, hm⟩ := (models_sentenceAOf_iff Err hErr).mp hA.sound
  obtain ⟨N, hN⟩ := (models_sentenceDOf_iff Err hErr).mp hD.sound m
  exact hm N hN

/-- For **any** Σ₁ definition `E` of `Err` in ℕ, `PA₁ ⊢ ∀m∃N E` implies `PA₁ ⊢ D`.  So, among the
renderings `∀m∃N E` with `E` Σ₁ and correct in ℕ, `D` is the most provable one. -/
theorem pa1Provable_D_of_any_definition (E : Semisentence ℒₒᵣ 2)
    (hE : Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 E) (hdef : ∀ N m : ℕ, ℕ ⊧/![N, m] E ↔ Err m N)
    (h : PA1Provable (∀¹ ∃¹ E)) : PA1Provable (sentenceDOf Err hErr) :=
  (bdh_b_of Err hErr).mpr (condition_of_pa1Provable E hE Err hdef h)

end OfPrimrec

/-! ## The earlier error relation `ErrSAT` (kept as a record)

`ErrSAT` reads the input through `cnfOfNat`, which is not polynomially faithful (see
`BDHEncoding.lean`); the corrected relation is `ErrSAT2`.  The statements below are correct but,
for `ErrSAT`, the sentence `A` is (informally) true for a trivial reason. -/

/-- `PA₁ ⊢ ∀m∃N errSATDef` implies `PA₁ ⊢ D` for the Parsons-based rendering. -/
theorem pa1Provable_D_of_errSATDef (h : PA1Provable (∀¹ ∃¹ errSATDef)) :
    PA1Provable (sentenceDOf ErrSAT errSAT_primrec) :=
  pa1Provable_D_of_any_definition ErrSAT errSAT_primrec errSATDef errSATDef_sigma1
    errSATDef_spec h

/-- (a) for `errSATDef`. -/
theorem bdh_a_errSATDef (h : ∃ m, ∀ N, ¬ ErrSAT m N) :
    PA1Provable (∃¹ ∀¹ ∼errSATDef) :=
  pa1Provable_exists_forall_not errSATDef errSATDef_sigma1 ErrSAT errSATDef_spec h

end PNPProvability
