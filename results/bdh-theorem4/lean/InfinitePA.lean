/-
  PA plus *all* true Π₁ sentences as a set of axioms.
  Uses the first-order calculus of Foundation, including its finitary
  support lemma. Relative to BDHMain.
-/
import BDHMain

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

def PAall : Theory ℒₒᵣ := 𝗣𝗔 ∪ {σ | TruePi1 σ}

theorem infinite_iff {φ : Sentence ℒₒᵣ} :
    (PAall ⊢ φ) ↔ PA1Provable φ := by
  constructor
  · intro h
    obtain ⟨⟨s, hs⟩, hp⟩ := Theory.compact_add_right
      (T := 𝗣𝗔) (U := {σ | TruePi1 σ}) h
    exact ⟨s.toList, fun σ hσ ↦ hs (Finset.mem_toList.mp hσ), hp⟩
  · intro h
    obtain ⟨π, hπ, hp⟩ := pa1Provable_iff.mp h
    have a : PAall ⊢ π := by_axm (Set.mem_union_right _ hπ)
    have b : PAall ⊢ π 🡒 φ := wk (Set.subset_union_left) hp
    exact b ⨀ a

theorem negative_sentence : (PAall ⊢ ∼sentenceA) ↔ (PAall ⊢ sentenceD) := by
  have l : 𝗣𝗔 ⊢ (∼sentenceA 🡒 sentenceD) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    simp [sentenceA, sentenceAOf, sentenceD, sentenceDOf, models_iff]
  have r : 𝗣𝗔 ⊢ (sentenceD 🡒 ∼sentenceA) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ ↦ ?_
    simp [sentenceA, sentenceAOf, sentenceD, sentenceDOf, models_iff]
  exact ⟨fun h ↦ wk (Set.subset_union_left) l ⨀ h,
         fun h ↦ wk (Set.subset_union_left) r ⨀ h⟩

def CorrectMachine : Prop := ∃ m, ∀ N, ¬ ErrSAT2 m N

theorem positive_iff : (PAall ⊢ sentenceA) ↔ CorrectMachine :=
  infinite_iff.trans ⟨fun p ↦ models_sentenceA_iff.mp p.sound, bdh_a⟩

theorem negative_iff : (PAall ⊢ ∼sentenceA) ↔ BDHConditionLen ErrSAT2 :=
  negative_sentence.trans (infinite_iff.trans bdh_b_length)

theorem decided_iff :
    ((PAall ⊢ sentenceA) ∨ (PAall ⊢ ∼sentenceA)) ↔
      CorrectMachine ∨ BDHConditionLen ErrSAT2 := by
  rw [positive_iff, negative_iff]

/-- Long intervals of correctness for every PA-provably total function. -/
def Escapes : Prop :=
  ∀ f : (Fin 1 → ℕ) → ℕ, ArithmeticTheory.ProvablyTotal 𝗣𝗔 f →
    ∀ cutoff : ℕ, ∃ k ≥ cutoff, ∃ m ≤ k, ∀ N ≤ f ![k], ¬ ErrSAT2 m N

lemma provablyTotal_add_const {f : (Fin 1 → ℕ) → ℕ}
    (hf : ArithmeticTheory.ProvablyTotal 𝗣𝗔 f) (c : ℕ) :
    ArithmeticTheory.ProvablyTotal 𝗣𝗔 (fun v ↦ f v + c) := by
  let g : List.Vector ℕ 1 → ℕ := fun v ↦ v.get 0 + c
  have gpr : Primrec g :=
    Primrec.nat_add.comp (Primrec.vector_get.comp .id (.const 0)) (Primrec.const c)
  have gp := (provablyTotal_of_primrec gpr).mono
      (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
  simpa [g, List.Vector.get_ofFn] using gp.comp (h := fun _ ↦ f) (fun _ ↦ hf)

theorem eventual_bound {Err : ℕ → ℕ → Prop} {f : (Fin 1 → ℕ) → ℕ}
    (hf : ArithmeticTheory.ProvablyTotal 𝗣𝗔 f) (M : ℕ)
    (hb : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ f ![k], Err m N) : BDHCondition Err := by
  refine condition_of_provablyTotal_bound (provablyTotal_add_const hf (f ![M])) ?_
  intro k m hm
  by_cases h : M ≤ k
  · obtain ⟨N, hN, he⟩ := hb k h m hm
    exact ⟨N, hN.trans (Nat.le_add_right _ _), he⟩
  · obtain ⟨N, hN, he⟩ := hb M le_rfl m (by omega)
    exact ⟨N, hN.trans (Nat.le_add_left _ _), he⟩

theorem no_negative_iff : (¬ (PAall ⊢ ∼sentenceA)) ↔ Escapes := by
  rw [negative_sentence, infinite_iff, bdh_b]
  constructor
  · intro h f hf cutoff
    by_contra! hbad
    exact h (eventual_bound hf cutoff hbad)
  · intro h hb
    obtain ⟨f, hf, he⟩ := condition_iff_provablyTotal_bound.mp hb
    obtain ⟨k, _, m, hm, hgood⟩ := h f hf 0
    obtain ⟨N, hN, hn⟩ := he k m hm
    exact hgood N hN hn

def IndependentHere : Prop := ¬ (PAall ⊢ sentenceA) ∧ ¬ (PAall ⊢ ∼sentenceA)

def FreshPrefixes : Prop :=
  ∀ f : (Fin 1 → ℕ) → ℕ, ArithmeticTheory.ProvablyTotal 𝗣𝗔 f →
    ∀ a : ℕ, ∃ k m, a < m ∧ m ≤ k ∧ ∀ N, Nat.size N ≤ f ![k] → ¬ ErrSAT2 m N


lemma finite_failures (h : ¬ CorrectMachine) (a : ℕ) :
    ∃ b, ∀ m ≤ a, ∃ N ≤ b, ErrSAT2 m N := by
  unfold CorrectMachine at h
  push Not at h
  induction a with
  | zero =>
    obtain ⟨N, hn⟩ := h 0
    refine ⟨N, fun m hm ↦ ⟨N, le_rfl, ?_⟩⟩
    rw [Nat.eq_zero_of_le_zero hm]
    exact hn
  | succ a ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨n, hn⟩ := h (a+1)
    refine ⟨b+n, fun m hm ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨n, Nat.le_add_left _ _, hn⟩
    · obtain ⟨N, hN, he⟩ := hb m (by omega)
      exact ⟨N, hN.trans (Nat.le_add_right _ _), he⟩

theorem independence_iff :
    IndependentHere ↔ (∀ m, ∃ N, ErrSAT2 m N) ∧ FreshPrefixes := by
  unfold IndependentHere
  rw [positive_iff, no_negative_iff]
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨?_, ?_⟩
    · unfold CorrectMachine at hn
      push Not at hn
      exact hn
    intro f hf a
    obtain ⟨b, hb⟩ := finite_failures hn a
    have hp := exp2_provablyTotal.mono (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
    have hg : ArithmeticTheory.ProvablyTotal 𝗣𝗔 (fun v ↦ 2 ^ f v) := by
      simpa [List.Vector.get_ofFn] using hp.comp (h := fun _ ↦ f) (fun _ ↦ hf)
    obtain ⟨k, _, m, hm, hs⟩ := he _ (provablyTotal_add_const hg b) 0
    refine ⟨k, m, ?_, hm, fun N hN ↦ hs N ((Nat.size_le.mp hN).le.trans
        (Nat.le_add_right _ _))⟩
    by_contra! hm'
    obtain ⟨N, hN, herr⟩ := hb m hm'
    exact hs N (hN.trans (Nat.le_add_left _ _)) herr
  · rintro ⟨h, hfresh⟩
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨N, he⟩ := h m
      exact hm N he
    intro f hf a
    obtain ⟨k, m, hma, hmk, hs⟩ := hfresh f hf a
    exact ⟨k, by omega, m, hmk, fun N hN ↦ hs N
      (Nat.size_le.mpr (lt_of_le_of_lt hN Nat.lt_two_pow_self))⟩

end PNPProvability

#print axioms PNPProvability.infinite_iff
#print axioms PNPProvability.negative_sentence
#print axioms PNPProvability.positive_iff
#print axioms PNPProvability.negative_iff
#print axioms PNPProvability.decided_iff
#print axioms PNPProvability.provablyTotal_add_const
#print axioms PNPProvability.eventual_bound
#print axioms PNPProvability.no_negative_iff
#print axioms PNPProvability.finite_failures
#print axioms PNPProvability.independence_iff
