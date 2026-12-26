/-
  THEOREM. The first limit of the fast growing hierarchy has a PA-provably
  total graph. We work with the pinned Lean 4.34 BDH development.
  The stack approach is inspired by FormalizedFormalLogic/AlphaCentauri,
  d4c452c709792036f9d3e688115ce5c2e5699441, FirstOrder/Arithmetic/{FastGrowing,ProvablyTotal/FastGrowing}.
  Here the levels on the stack are natural numbers. Level zero consumes
  its entire counter by addition. Two applications of ordinary PA induction
  suffice for termination, including on nonstandard inputs.
-/
import InfinitePA
import BDHFiniteLevels
import Foundation.FirstOrder.Arithmetic.HFS.Vec
import Foundation.FirstOrder.Arithmetic.HFS.PRF

namespace PNPProvability.OmegaStage
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

noncomputable section
section Machine
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def state (x a k r : V) : V := ⟪x, ⟪a,k⟫ ∷ r⟫

def frame (x a k r : V) : V :=
  if a = 0 then ⟪x + k, r⟫
  else if k = 0 then ⟪x, r⟫
  else state x (a - 1) x (⟪a,k - 1⟫ ∷ r)

def next (u : V) : V :=
  if π₂ u = 0 then u else
  frame (π₁ u) (π₁ (fstIdx (π₂ u))) (π₂ (fstIdx (π₂ u))) (sndIdx (π₂ u))

@[simp] lemma stop (x : V) : next ⟪x, 0⟫ = ⟪x, 0⟫ := by simp [next]

lemma base (x k r : V) : next (state x 0 k r) = ⟪x+k,r⟫ := by
  simp [state, next, frame]

lemma pop (x a r : V) : next (state x a 0 r) = ⟪x,r⟫ := by
  by_cases h : a = 0 <;> simp [state, next, frame, h]

lemma push (x a k r : V) :
    next (state x (a+1) (k+1) r) = state x a x (⟪a+1,k⟫ ∷ r) := by
  simp [state, next, frame]

def nextDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “v u. ∃ l, !pi₂Def l u ∧
   ((l = 0 ∧ v = u) ∨ (l ≠ 0 ∧ ∃ x, !pi₁Def x u ∧ ∃ z, !fstIdxDef z l ∧
     ∃ r, !sndIdxDef r l ∧ ∃ a, !pi₁Def a z ∧ ∃ k, !pi₂Def k z ∧
      ((a = 0 ∧ !pairDef v (x+k) r) ∨ (a ≠ 0 ∧
        ((k = 0 ∧ !pairDef v x r) ∨ (k ≠ 0 ∧
         ∃ i, !subDef i a 1 ∧ ∃ j, !subDef j k 1 ∧
         ∃ p, !pairDef p a j ∧ ∃ q, !pairDef q i x ∧
         ∃ b, !adjoinDef b p r ∧ ∃ c, !adjoinDef c q b ∧ !pairDef v x c))))))”

instance next_def : 𝚺ᴬ₁-Function₁ (next : V → V) via nextDef := .mk fun v ↦ by
  by_cases hl : π₂ (v 1) = 0
  · simp [nextDef, next, hl]
  by_cases ha : π₁ (fstIdx (π₂ (v 1))) = 0
  · simp [nextDef, next, frame, hl, ha]
  by_cases hk : π₂ (fstIdx (π₂ (v 1))) = 0 <;>
    simp [nextDef, next, frame, state, hl, ha, hk]

def spec : PR.Blueprint 1 where
  zero := .mkSigma “v s. v = s”
  succ := .mkSigma “v t j s. !nextDef v t”

def engine : PR.Construction V spec where
  zero v := v 0
  succ _ _ u := next u
  zero_defined := .mk fun v ↦ by simp [spec]
  succ_defined := .mk fun v ↦ by
    simp only [spec, HierarchySymbol.Semiformula.val_mkSigma]
    simp [Semiformula.eval_substs, next_def.iff]

def run (n s : V) := engine.result ![s] n

@[simp] lemma start (u : V) : run 0 u = u := engine.result_zero ![u]

@[simp] lemma advance (n u : V) : run (n + 1) u = next (run n u) :=
  engine.result_succ ![u] n

instance run_def : 𝚺ᴬ₁-Function₂ (run : V → V → V) via spec.resultDef := .mk fun v ↦ by
  simp [run, engine.result_defined.iff, Matrix.fun_eq_vec_one]

instance run_is : 𝚺ᴬ₁-Function₂ (run : V → V → V) := run_def.to_definable

lemma concatRun (u m n : V) : run (m+n) u = run n (run m u) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => rw [← add_assoc, advance, ih, advance]

@[simp] lemma run_stop (n x : V) : run n ⟪x,0⟫ = ⟪x,0⟫ := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih]

def Path (u v : V) : Prop := ∃ n, run n u = v

lemma single (u : V) : Path u (next u) :=
  ⟨0+1, by rw [advance, start]⟩

lemma join {u v w : V} (l : Path u v) (r : Path v w) : Path u w := by
  obtain ⟨m, rfl⟩ := l
  obtain ⟨n, rfl⟩ := r
  exact ⟨m+n, concatRun u m n⟩

lemma atMostOne {u a b : V} (l : Path u ⟪a,0⟫) (r : Path u ⟪b,0⟫) : a = b := by
  obtain ⟨m, hm⟩ := l
  obtain ⟨n, hn⟩ := r
  have h₁ : run (m+n) u = ⟪a,0⟫ := by rw [concatRun, hm, run_stop]
  have h₂ : run (m+n) u = ⟪b,0⟫ := by rw [add_comm, concatRun, hn, run_stop]
  simpa using h₁.symm.trans h₂

/-- Finite-run graph in the object language. Its five arguments are
    the level, counter, continuation, input, and output, in that order. -/
def evalFrame : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “a k r x y. ∃ p, !pairDef p a k ∧ ∃ q, !adjoinDef q p r ∧
    ∃ u, !pairDef u x q ∧ ∃ v, !pairDef v y r ∧ ∃ n, !(spec.resultDef) v n u”

instance eval_frame_defined :
    𝚺ᴬ₁.Defined (fun v : Fin 5 → V ↦ Path (state (v 3) (v 0) (v 1) (v 2))
      ⟪v 4,v 2⟫) evalFrame :=
  .mk fun v ↦ by
    simp [evalFrame, Path, state]
    exact exists_congr fun _ ↦ eq_comm

def Done (a k : V) : Prop := ∀ r x : V, ∃ y, Path (state x a k r) ⟪y,r⟫

def covers : Semisentence ℒₒᵣ 1 := “a. ∀ k r x, ∃ y, !evalFrame a k r x y”

lemma covers_iff (a : V) : V ⊧/![a] covers ↔ ∀ k, Done a k := by
  simp [covers, Done, eval_frame_defined.iff]

def progress : Semisentence ℒₒᵣ 1 :=
  “k. ∀ a, (∀ l r x, ∃ y, !evalFrame a l r x y) → ∀ r x, ∃ y, !evalFrame (a+1) k r x y”

lemma progress_iff (k : V) :
    V ⊧/![k] progress ↔ ∀ a : V, (∀ l, Done a l) → Done (a+1) k := by
  simp [progress, Done, eval_frame_defined.iff]

end Machine

section Termination
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance is1 : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance

/-- A fixed counter is sufficient to pass between consecutive levels.
    The quantified induction formula also ranges over continuations. -/
theorem counterInduction (k : V) :
    ∀ a : V, (∀ l, Done a l) → Done (a+1) k := by
  apply (progress_iff k).mp
  apply model_succ_induction progress _ _ k
  · apply (progress_iff _).mpr
    intro a _ r x
    exact ⟨x, by simpa only [pop] using single (state x (a+1) 0 r)⟩
  · intro l h
    apply (progress_iff _).mpr
    intro a lower r x
    obtain ⟨z, hz⟩ := lower x (⟪a+1,l⟫ ∷ r) x
    obtain ⟨y, hy⟩ := (progress_iff _).mp h a lower r z
    refine ⟨y, join (single _) ?_⟩
    rw [push]
    exact join hz hy

theorem levelInduction (a : V) : ∀ k, Done a k := by
  apply (covers_iff _).mp
  apply model_succ_induction covers _ _ a
  · apply (covers_iff _).mpr
    intro k r x
    exact ⟨x+k, by simpa only [base] using single (state x 0 k r)⟩
  · intro i h
    apply (covers_iff _).mpr
    exact fun k ↦ counterInduction k i ((covers_iff _).mp h)

end Termination

/-- Standard interpretation of an arbitrary finite stack frame. -/
theorem computes (a k x r : ℕ) :
    Path (state x a k r) ⟪(ONote.fastGrowing (ONote.ofNat a))^[k] x, r⟫ := by
  induction a generalizing k x r with
  | zero =>
    have iter : (ONote.fastGrowing (ONote.ofNat 0))^[k] x = x+k := by
      change (ONote.fastGrowing 0)^[k] x = x+k
      rw [ONote.fastGrowing_zero]
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [iter]
    simpa only [base] using single (state x 0 k r)
  | succ a lower =>
    induction k generalizing x r with
    | zero => simpa only [pop, Function.iterate_zero_apply] using single (state x (a+1) 0 r)
    | succ k ih =>
      apply join (single _)
      rw [push, Function.iterate_succ_apply]
      apply join (lower x x (⟪a+1,k⟫ ∷ r))
      have fv : ONote.fastGrowing (ONote.ofNat (a+1)) x =
          (ONote.fastGrowing (ONote.ofNat a))^[x] x := by
        rw [fastGrowing_ofNat_succ]
      rw [fv]
      exact ih _ r

/-- For the pinned ONote fundamental sequence the finite index is x+1. -/
def omegaNote : ONote := ONote.oadd 1 1 0

theorem diagonal (x : ℕ) :
    ONote.fastGrowing omegaNote x = ONote.fastGrowing (ONote.ofNat (x+1)) x := by
  have h : ONote.fundamentalSequence omegaNote = Sum.inr (fun n ↦ ONote.ofNat (n+1)) := rfl
  rw [ONote.fastGrowing_limit _ h]

def omegaGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “y x. !evalFrame (x+1) 1 0 x y”


lemma eval_omega {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (w : Fin 2 → V) :
    omegaGraph.val.Evalb w ↔ Path (state (w 1) (w 1 + 1) 1 0) ⟪w 0,0⟫ := by
  rw [omegaGraph, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs]
  have e : Semiterm.val w Empty.elim ∘ (![‘(#1 + 1)’, ‘1’, ‘0’, #1, #0] :
      Fin 5 → Semiterm ℒₒᵣ Empty 2) = ![w 1 + 1, 1, 0, w 1, w 0] := by
    funext i
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=
      (show ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp
  rw [e]
  exact eval_frame_defined.iff (v := ![w 1 + 1, 1, 0, w 1, w 0])

lemma eq_result {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (u y x : V)
    (h : Path u ⟪y,0⟫) : Path u ⟪x,0⟫ ↔ x = y := by
  constructor
  · exact fun h' ↦ atMostOne h' h
  · intro e
    rw [e]
    exact h

lemma finite_contract (a x y : ℕ) : Path (state x a 1 0) ⟪y,0⟫ ↔
    y = ONote.fastGrowing (ONote.ofNat a) x :=
  eq_result (state x a 1 0) ((ONote.fastGrowing (ONote.ofNat a))^[1] x) y
    (computes a 1 x 0)

theorem graphMeaning (w : Fin 2 → ℕ) :
    omegaGraph.val.Evalb w ↔ w 0 = ONote.fastGrowing omegaNote (w 1) := by
  rw [diagonal]
  exact (eval_omega w).trans (finite_contract (w 1+1) (w 1) (w 0))

theorem omega_normal : omegaNote.NF := by unfold omegaNote; infer_instance

theorem omega_repr : omegaNote.repr = Ordinal.omega0 := by simp [omegaNote]

/-- Both totality and single-valuedness are theorems of object PA. -/
theorem omega_functional : ArithmeticTheory.ProvablyFunctionalVia 𝗣𝗔
    (fun w : Fin 1 → ℕ ↦ ONote.fastGrowing omegaNote (w 0)) omegaGraph := by
  refine ArithmeticTheory.ProvablyFunctionalVia.of_models (.mk graphMeaning) ?_
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have h (x : V) : ∃ y : V, Path (state x (x + 1) 1 0) ⟪y,0⟫ :=
    levelInduction (x+1) 1 0 x
  choose f hf using h
  refine ⟨fun v ↦ f (v 0), .mk fun w ↦ ?_⟩
  exact (eval_omega w).trans (eq_result (state (w 1) (w 1 + 1) 1 0) (f (w 1)) (w 0) (hf _))

theorem pa_total : 𝗣𝗔 ⊢ totalitySentence omegaGraph := omega_functional.total

theorem omega_total : ArithmeticTheory.ProvablyTotal 𝗣𝗔
    (fun w : Fin 1 → ℕ ↦ ONote.fastGrowing omegaNote (w 0)) :=
  ⟨omegaGraph, omega_functional.toProvablyTotalVia⟩

theorem condition_at_omega {Err : ℕ → ℕ → Prop} (M : ℕ)
    (h : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ ONote.fastGrowing omegaNote k, Err m N) :
    BDHCondition Err := eventual_bound omega_total M h

theorem reverse_at_omega (M : ℕ)
    (h : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ ONote.fastGrowing omegaNote k, ErrSAT2 m N) :
    PAall ⊢ ∼sentenceA :=
  negative_sentence.mpr (infinite_iff.mpr (bdh_b.mpr (condition_at_omega M h)))

/-- The input-length variant allows numerical codes larger than the
    original bound. PA-provably total exponentiation converts lengths. -/
theorem condition_at_omega_len {Err : ℕ → ℕ → Prop} (M : ℕ)
    (h : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N, Nat.size N ≤ ONote.fastGrowing omegaNote k ∧ Err m N) :
    BDHCondition Err := by
  have hp : ArithmeticTheory.ProvablyTotal 𝗣𝗔
      (fun w : Fin 1 → ℕ ↦ 2 ^ ONote.fastGrowing omegaNote (w 0)) := by
    have h₂ := exp2_provablyTotal.mono (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
    simpa [List.Vector.get_ofFn] using h₂.comp
      (h := fun _ v ↦ ONote.fastGrowing omegaNote (v 0)) (fun _ ↦ omega_total)
  apply eventual_bound hp M
  intro k hk m hm
  obtain ⟨N, hN, he⟩ := h k hk m hm
  exact ⟨N, le_of_lt (Nat.size_le.mp hN), he⟩

theorem reverse_at_omega_len (M : ℕ)
    (h : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N, Nat.size N ≤ ONote.fastGrowing omegaNote k ∧ ErrSAT2 m N) :
    PAall ⊢ ∼sentenceA :=
  negative_sentence.mpr (infinite_iff.mpr (bdh_b.mpr (condition_at_omega_len M h)))

#print axioms levelInduction
#print axioms computes
#print axioms diagonal
#print axioms omega_normal
#print axioms omega_repr
#print axioms graphMeaning
#print axioms omega_functional
#print axioms pa_total
#print axioms omega_total
#print axioms condition_at_omega
#print axioms reverse_at_omega
#print axioms condition_at_omega_len
#print axioms reverse_at_omega_len

end
end PNPProvability.OmegaStage
