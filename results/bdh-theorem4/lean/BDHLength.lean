/-
  Theorem 4 (b) with the bound read as input LENGTH: "every machine `m ≤ k` errs on some input
  of length `|N| = Nat.size N ≤ b`".  It is equivalent to the code-bound version `BDHCondition`
  (`N ≤ b`), because `b ↦ 2^b` is `𝗜𝚺₁`-provably total (Parsons, via AlphaCentauri).
-/
import BDHTheorem4

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Length version of `BDHCondition`: `θ(b,k)` true in ℕ implies that every machine `m ≤ k`
errs on some input of binary length at most `b`. -/
def BDHConditionLen (Err : ℕ → ℕ → Prop) : Prop :=
  ∃ θ : Semisentence ℒₒᵣ 2, Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 θ ∧
    𝗣𝗔 ⊢ (∀¹ ∃¹ θ : Sentence ℒₒᵣ) ∧
    ∀ k b : ℕ, ℕ ⊧/![b, k] θ → ∀ m ≤ k, ∃ N, Nat.size N ≤ b ∧ Err m N

lemma conditionLen_of_condition {Err : ℕ → ℕ → Prop} (h : BDHCondition Err) :
    BDHConditionLen Err := by
  obtain ⟨θ, hθ, htot, hsound⟩ := h
  refine ⟨θ, hθ, htot, fun k b hk m hm ↦ ?_⟩
  obtain ⟨N, hN, hE⟩ := hsound k b hk m hm
  exact ⟨N, Nat.size_le.mpr (lt_of_le_of_lt hN Nat.lt_two_pow_self), hE⟩

lemma exp2_primrec : Primrec fun v : List.Vector ℕ 1 ↦ 2 ^ v.get 0 :=
  primrec_pow.comp (Primrec.const 2) (Primrec.vector_get.comp Primrec.id (Primrec.const 0))

lemma exp2_provablyTotal :
    ArithmeticTheory.ProvablyTotal 𝗜𝚺₁ (fun v : Fin 1 → ℕ ↦ 2 ^ (List.Vector.ofFn v).get 0) :=
  provablyTotal_of_primrec exp2_primrec

/-- A Σ₁ graph `G(c, b)` of `b ↦ 2^b` whose totality `𝗜𝚺₁` proves. -/
noncomputable def exp2Graph : 𝚺ᴬ₁.Semisentence 2 := exp2_provablyTotal.choose

lemma exp2Graph_spec :
    ArithmeticTheory.ProvablyTotalVia 𝗜𝚺₁
      (fun v : Fin 1 → ℕ ↦ 2 ^ (List.Vector.ofFn v).get 0) exp2Graph :=
  exp2_provablyTotal.choose_spec

lemma exp2Graph_nat (c b : ℕ) : ℕ ⊧/![c, b] exp2Graph.val ↔ c = 2 ^ b := by
  have := exp2Graph_spec.graph_iff (v := ![c, b])
  have h0 : (List.Vector.ofFn fun x : Fin 1 ↦ (![c, b] : Fin 2 → ℕ) x.succ).get 0 = b := by
    rw [List.Vector.get_ofFn]; rfl
  rw [this, h0]
  rfl

/-- `θ'(c,k) := ∃ b, θ(b,k) ∧ c = 2^b`. -/
noncomputable def expFormula (θ : Semisentence ℒₒᵣ 2) : Semisentence ℒₒᵣ 2 :=
  “c k. ∃ b, !θ b k ∧ !exp2Graph.val c b”

set_option maxRecDepth 8000 in
lemma condition_of_conditionLen {Err : ℕ → ℕ → Prop} (h : BDHConditionLen Err) :
    BDHCondition Err := by
  obtain ⟨θ, hθ, htot, hsound⟩ := h
  refine ⟨expFormula θ, ?_, ?_, ?_⟩
  · have := exp2Graph.sigma_prop
    simp [expFormula, hθ, this]
  · refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
    have hT := models_of_provable (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) htot
    simp [models_iff] at hT
    rw [models_iff]
    simp [expFormula]
    intro k
    obtain ⟨b, hb⟩ := hT k
    obtain ⟨c, hc⟩ := exp2Graph_spec.models V ![b]
    exact ⟨c, b, hb, hc⟩
  · intro k c hk m hm
    simp [expFormula] at hk
    obtain ⟨b, hb, hc⟩ := hk
    have hc' : c = 2 ^ b := (exp2Graph_nat c b).mp hc
    obtain ⟨N, hN, hE⟩ := hsound k b hb m hm
    exact ⟨N, hc' ▸ (Nat.size_le.mp hN).le, hE⟩

lemma condition_iff_conditionLen {Err : ℕ → ℕ → Prop} :
    BDHCondition Err ↔ BDHConditionLen Err :=
  ⟨conditionLen_of_condition, condition_of_conditionLen⟩

/-- **Theorem 4 (b), length form**: `PA₁ ⊢ D` iff there is a Σ₁ `θ(b,k)` with
`𝗣𝗔 ⊢ ∀k ∃b θ(b,k)` such that `θ(b,k)` true in ℕ implies that every machine `m ≤ k` errs on some
input of length at most `b`. -/
theorem bdh_b_length_of (Err : ℕ → ℕ → Prop) (hErr : PrimrecPred fun p : ℕ × ℕ ↦ Err p.1 p.2) :
    PA1Provable (sentenceDOf Err hErr) ↔ BDHConditionLen Err :=
  (bdh_b_of Err hErr).trans condition_iff_conditionLen

/-- **Theorem 4 (c), length form.** -/
theorem bdh_c_length_of (Err : ℕ → ℕ → Prop) (hErr : PrimrecPred fun p : ℕ × ℕ ↦ Err p.1 p.2) :
    (PA1Provable (sentenceAOf Err hErr) ∨ PA1Provable (sentenceDOf Err hErr)) ↔
      (∃ m, ∀ N, ¬ Err m N) ∨ BDHConditionLen Err := by
  rw [bdh_c_of, condition_iff_conditionLen]

end PNPProvability
