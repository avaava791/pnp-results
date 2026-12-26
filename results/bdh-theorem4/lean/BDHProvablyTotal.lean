/-
  The condition of Theorem 4 (b) ("a Σ₁ relation θ(b,k) that 𝗣𝗔 proves total in k") is
  equivalent to the classical formulation "the error bound is dominated, at every argument,
  by a 𝗣𝗔-provably total function", with AlphaCentauri's standard notion
  `ArithmeticTheory.ProvablyTotal` (a Σ₁ formula defining the graph of `f` in ℕ whose totality
  sentence 𝗣𝗔 proves).

  * `condition_of_provablyTotal_bound` (⇐) : direct.
  * `provablyTotal_bound_of_condition` (⇒) : `f` is read off from the minimal-pair refinement
    `minimalGraph` of θ (Δ₀ minimisation, AlphaCentauri).  The uniqueness lemma used for it is
    `private` in AlphaCentauri; it is copied here (`models_existsUnique_minimalPairGraph'`,
    same statement and proof).
  * `condition_of_primrec_eventual_bound` : an eventual primitive recursive bound suffices.
-/
import BDHTheorem4

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

section Copied
/-! Copied from AlphaCentauri `ProvablyTotal/Basic.lean` (where these are `private`). -/

variable {k : ℕ} {V : Type*} [ORingStructure V]

private lemma definablePred_existsAtSum' (θ : 𝚺ᴬ₀.Semisentence (k + 2)) (v : Fin k → V) :
    𝚺ᴬ₀-Predicate fun n ↦ (existsAtSum θ).Evalb (n :> v) :=
  HierarchySymbol.Definable.mkPolarity (Γ := 𝚺) (m := 0)
    (Rew.bind (#0 :> fun i ↦ &(v i)) Empty.elim ▹ existsAtSum θ)
    (Bounding.Hierarchy.rew _ (by simp [existsAtSum])) fun w ↦ by
      simp [Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', Empty.eq_elim]

private lemma definablePred_pairGraph' (θ : 𝚺ᴬ₀.Semisentence (k + 2)) (n₀ : V) (v : Fin k → V) :
    𝚺ᴬ₀-Predicate fun y ↦ (pairGraph θ).Evalb (n₀ :> y :> v) :=
  HierarchySymbol.Definable.mkPolarity (Γ := 𝚺) (m := 0)
    (Rew.bind (&n₀ :> #0 :> fun i ↦ &(v i)) Empty.elim ▹ pairGraph θ)
    (Bounding.Hierarchy.rew _ (by simp [pairGraph])) fun w ↦ by
      simp [Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', Empty.eq_elim]

open PeanoMinus in
lemma models_existsUnique_minimalPairGraph' {θ : 𝚺ᴬ₀.Semisentence (k + 2)}
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {v : Fin k → V} (hex : ∃ y z : V, θ.val.Evalb (z :> y :> v)) :
    (∃ y, (minimalPairGraph θ).Evalb (y :> v)) ∧
      ∀ y y', (minimalPairGraph θ).Evalb (y :> v) → (minimalPairGraph θ).Evalb (y' :> v) →
        y = y' := by
  obtain ⟨y₀, z₀, hz₀⟩ := hex
  have hP : (existsAtSum θ).Evalb ((z₀ + y₀) :> v) :=
    (eval_existsAtSum θ _).mpr ⟨y₀, by simp, z₀, by simp, by simp, by simpa using hz₀⟩
  obtain ⟨n₀, hn₀, hnmin⟩ := InductionOnBroadHierarchy.least_number 𝚺 0
    (definablePred_existsAtSum' θ v) hP
  obtain ⟨y₁, hy₁len, z₁, hz₁len, hsum₁, hθ₁⟩ := (eval_existsAtSum θ _).mp hn₀
  have hPy : (pairGraph θ).Evalb (n₀ :> y₁ :> v) :=
    (eval_pairGraph θ _).mpr ⟨z₁, hz₁len, hsum₁, hθ₁⟩
  obtain ⟨ymin, hymin, hyminmin⟩ := InductionOnBroadHierarchy.least_number 𝚺 0
    (definablePred_pairGraph' θ n₀ v) hPy
  have toExistsAtSum : ∀ {n y : V}, (∃ z ≤ n, z + y = n ∧ θ.val.Evalb (z :> y :> v)) →
      ∃ y' ≤ n, ∃ z' ≤ n, z' + y' = n ∧ θ.val.Evalb (z' :> y' :> v) := by
    rintro n y ⟨z, hzn, hsum, hθ⟩
    exact ⟨y, by rw [← hsum]; simp, z, hzn, hsum, hθ⟩
  refine ⟨⟨ymin, ?_⟩, ?_⟩
  · simp only [eval_minimalPairGraph]
    exact ⟨n₀, by simpa using hymin, by simpa using hnmin, by simpa using hyminmin⟩
  · rintro y y' hy hy'
    simp only [eval_minimalPairGraph] at hy hy'
    obtain ⟨n, hyA, hyB, hyC⟩ := hy
    obtain ⟨n', hy'A, hy'B, hy'C⟩ := hy'
    have hnn' : n = n' := by
      rcases lt_trichotomy n n' with hlt | rfl | hlt
      · exact absurd (toExistsAtSum hyA) (hy'B n hlt)
      · rfl
      · exact absurd (toExistsAtSum hy'A) (hyB n' hlt)
    subst hnn'
    rcases lt_trichotomy y y' with hlt | rfl | hlt
    · exact absurd hyA (hy'C y hlt)
    · rfl
    · exact absurd hy'A (hyC y' hlt)

end Copied

lemma fin1_eq {α : Type*} (v : Fin 1 → α) : v = ![v 0] := by
  funext i; rw [Fin.fin_one_eq_zero i]; rfl

lemma fin2_eq {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.fin_one_eq_zero j]; rfl

/-- (⇐) A bound by a `𝗣𝗔`-provably total function gives condition (b). -/
theorem condition_of_provablyTotal_bound {Err : ℕ → ℕ → Prop} {f : (Fin 1 → ℕ) → ℕ}
    (hf : ArithmeticTheory.ProvablyTotal 𝗣𝗔 f)
    (hb : ∀ k, ∀ m ≤ k, ∃ N ≤ f ![k], Err m N) : BDHCondition Err := by
  obtain ⟨φ, hφ⟩ := hf
  refine ⟨φ.val, φ.sigma_prop, ?_, ?_⟩
  · exact hφ.total
  · intro k b hθ m hm
    have hb' : b = f ![k] := by
      have h2 := (hφ.graph_iff (v := ![b, k])).mp hθ
      have h3 : (fun i : Fin 1 ↦ (![b, k] : Fin 2 → ℕ) i.succ) = ![k] := by
        rw [fin1_eq (fun i : Fin 1 ↦ (![b, k] : Fin 2 → ℕ) i.succ)]; rfl
      rw [h3] at h2
      exact h2
    subst hb'
    exact hb k m hm

/-- (⇒) Condition (b) gives a bound by a `𝗣𝗔`-provably total function, at every argument. -/
theorem provablyTotal_bound_of_condition {Err : ℕ → ℕ → Prop} (h : BDHCondition Err) :
    ∃ f : (Fin 1 → ℕ) → ℕ, ArithmeticTheory.ProvablyTotal 𝗣𝗔 f ∧
      ∀ k, ∀ m ≤ k, ∃ N ≤ f ![k], Err m N := by
  classical
  obtain ⟨θ, hθ, htot, hsound⟩ := h
  let θ' : 𝚺ᴬ₁.Semisentence 2 := .mkSigma θ hθ
  let Mx := minimalGraphMatrix θ'
  have hEquiv : 𝗣𝗔 ⊢ ∀¹* (θ'.val 🡘 ∃¹ Mx.val) := provable_iff_exists_minimalGraphMatrix 𝗣𝗔 θ'
  have hModel : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (v : Fin 2 → V),
      V ⊧/v θ ↔ ∃ z, Mx.val.Evalb (z :> v) := fun V _ _ ↦
    models_iff_exists_minimalGraphMatrix.mp (models_of_provable inferInstance hEquiv)
  have hEx : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : V),
      (∃ y, (minimalPairGraph Mx).Evalb (y :> ![x])) ∧
        ∀ y y', (minimalPairGraph Mx).Evalb (y :> ![x]) →
          (minimalPairGraph Mx).Evalb (y' :> ![x]) → y = y' := by
    intro V _ _ x
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (U := 𝗣𝗔) inferInstance
    have hT := models_of_provable (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) htot
    simp [models_iff] at hT
    obtain ⟨y, hy⟩ : ∃ y : V, V ⊧/![y, x] θ := by simpa using hT x
    obtain ⟨z, hz⟩ := (hModel V ![y, x]).mp hy
    exact models_existsUnique_minimalPairGraph' ⟨y, z, by simpa using hz⟩
  let f : (Fin 1 → ℕ) → ℕ := fun v ↦ Classical.choose (hEx ℕ (v 0)).1
  have hfspec : ∀ v : Fin 1 → ℕ, (minimalPairGraph Mx).Evalb (f v :> ![v 0]) := fun v ↦
    Classical.choose_spec (hEx ℕ (v 0)).1
  have hdef : HierarchySymbol.DefinedFunction (V := ℕ) f (minimalGraph θ') := .mk fun w ↦ by
    have hw : (w ·.succ) = ![w 1] := by rw [fin1_eq (w ·.succ)]; rfl
    have hw' : w = w 0 :> ![w 1] := fin2_eq w
    show (minimalPairGraph Mx).Evalb w ↔ w 0 = f (w ·.succ)
    rw [hw]
    constructor
    · intro h
      rw [hw'] at h
      exact (hEx ℕ (w 1)).2 _ _ h (by simpa using hfspec ![w 1])
    · intro h
      rw [hw', h]
      simpa using hfspec ![w 1]
  refine ⟨f, ⟨minimalGraph θ', ArithmeticTheory.ProvablyTotalVia.of_models hdef ?_⟩, ?_⟩
  · intro V _ _ v
    rw [fin1_eq v]
    exact (hEx V (v 0)).1
  · intro k m hm
    have h1 := hfspec ![k]
    simp only [eval_minimalPairGraph] at h1
    obtain ⟨n, ⟨z, -, -, hz⟩, -, -⟩ := h1
    have hθk : ℕ ⊧/![f ![k], k] θ := (hModel ℕ ![f ![k], k]).mpr ⟨z, hz⟩
    exact hsound k (f ![k]) hθk m hm

/-- Condition (b) is equivalent to: the error bound is dominated, at every argument, by a
`𝗣𝗔`-provably total function. -/
theorem condition_iff_provablyTotal_bound {Err : ℕ → ℕ → Prop} :
    BDHCondition Err ↔ ∃ f : (Fin 1 → ℕ) → ℕ, ArithmeticTheory.ProvablyTotal 𝗣𝗔 f ∧
      ∀ k, ∀ m ≤ k, ∃ N ≤ f ![k], Err m N :=
  ⟨provablyTotal_bound_of_condition, fun ⟨_, hf, hb⟩ ↦ condition_of_provablyTotal_bound hf hb⟩

/-- **Theorem 4 (b), classical form**: `PA₁ ⊢ D` iff some `𝗣𝗔`-provably total `f` bounds, at
every `k`, an error of every machine `m ≤ k`. -/
theorem bdh_b_provablyTotal_of (Err : ℕ → ℕ → Prop) (hErr : PrimrecPred fun p : ℕ × ℕ ↦ Err p.1 p.2) :
    PA1Provable (sentenceDOf Err hErr) ↔ ∃ f : (Fin 1 → ℕ) → ℕ, ArithmeticTheory.ProvablyTotal 𝗣𝗔 f ∧
      ∀ k, ∀ m ≤ k, ∃ N ≤ f ![k], Err m N :=
  (bdh_b_of Err hErr).trans condition_iff_provablyTotal_bound

/-- An eventual bound by a primitive recursive function gives condition (b) (Parsons'
theorem makes the bound `𝗜𝚺₁`-provably total). -/
theorem condition_of_primrec_eventual_bound {Err : ℕ → ℕ → Prop} (g : ℕ → ℕ) (hg : Primrec g)
    (M : ℕ) (hb : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ g k, Err m N) : BDHCondition Err := by
  let g' : List.Vector ℕ 1 → ℕ := fun v ↦ g (v.get 0) + g M
  have hg' : Primrec g' :=
    Primrec.nat_add.comp (hg.comp (Primrec.vector_get.comp .id (.const 0))) (Primrec.const _)
  have hPT := (provablyTotal_of_primrec hg').mono
    (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  refine condition_of_provablyTotal_bound hPT fun k m hm ↦ ?_
  simp only [g', List.Vector.get_ofFn, Matrix.cons_val_zero]
  by_cases hk : M ≤ k
  · obtain ⟨N, hN, hE⟩ := hb k hk m hm
    exact ⟨N, hN.trans (Nat.le_add_right _ _), hE⟩
  · obtain ⟨N, hN, hE⟩ := hb M le_rfl m (hm.trans (by omega))
    exact ⟨N, hN.trans (Nat.le_add_left _ _), hE⟩

end PNPProvability
