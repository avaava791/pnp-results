/-
  Prefix vs own-index bounds. No monotonicity of the numerical bound.
-/
import InfinitePA

namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

abbrev NumFun := (Fin 1 → ℕ) → ℕ
abbrev PT (f : NumFun) := ArithmeticTheory.ProvablyTotal 𝗣𝗔 f

/-- Collect witnesses for the graph of f, not for the unproved SAT assertion. -/
theorem majorant {f : NumFun} (hf : PT f) :
    ∃ g : NumFun, PT g ∧ ∀ k, ∀ m ≤ k, f ![m] ≤ g ![k] := by
  obtain ⟨φ, hφ⟩ := hf
  let G := fun m N : ℕ ↦ N = f ![m]
  have hg : ∀ N m, ℕ ⊧/![N,m] φ.val ↔ G m N := by
    intro N m
    have hu : (fun i : Fin 1 ↦ (![N, m] : Fin 2 → ℕ) i.succ) = ![m] := by
      rw [fin1_eq (fun i : Fin 1 ↦ (![N, m] : Fin 2 → ℕ) i.succ)]
      rfl
    have h := hφ.graph_iff (v := ![N,m])
    rw [hu] at h
    exact h
  have h := condition_of_pa1Provable φ.val φ.sigma_prop G hg
    (PA1Provable.of_pa hφ.total)
  obtain ⟨g, hp, hb⟩ := condition_iff_provablyTotal_bound.mp h
  refine ⟨g, hp, fun k m hm ↦ ?_⟩
  obtain ⟨N, hN, heq⟩ := hb k m hm
  exact le_trans (le_of_eq (Eq.symm heq)) hN

theorem pointwise_iff {Err : ℕ → ℕ → Prop} :
    BDHCondition Err ↔ ∃ f : NumFun, PT f ∧ ∀ m, ∃ N ≤ f ![m], Err m N := by
  constructor
  · intro h
    obtain ⟨f, hp, hb⟩ := condition_iff_provablyTotal_bound.mp h
    exact ⟨f, hp, fun m ↦ hb m m le_rfl⟩
  · rintro ⟨f, hp, hb⟩
    obtain ⟨g, hg, hfg⟩ := majorant hp
    refine condition_of_provablyTotal_bound hg (fun k m hm ↦ ?_)
    obtain ⟨N, hN, he⟩ := hb m
    exact ⟨N, hN.trans (hfg k m hm), he⟩

theorem neg_own_length :
    (PAall ⊢ ∼sentenceA) ↔
      ∃ f : NumFun, PT f ∧ ∀ m, ∃ N, Nat.size N ≤ f ![m] ∧ ErrSAT2 m N := by
  rw [negative_sentence, infinite_iff, bdh_b, pointwise_iff]
  constructor
  · rintro ⟨f, hf, hb⟩
    refine ⟨f, hf, fun m ↦ ?_⟩
    obtain ⟨N, hN, he⟩ := hb m
    exact ⟨N, Nat.size_le.mpr (lt_of_le_of_lt hN Nat.lt_two_pow_self), he⟩
  · rintro ⟨f, hf, hb⟩
    have hp := exp2_provablyTotal.mono (inferInstance : (𝗜𝚺₁ : ArithmeticTheory) ⪯ 𝗣𝗔)
    have hg : PT (fun v ↦ 2 ^ f v) := by
      simpa [List.Vector.get_ofFn] using hp.comp (h := fun _ ↦ f) (fun _ ↦ hf)
    refine ⟨_, hg, fun m ↦ ?_⟩
    obtain ⟨N, hN, he⟩ := hb m
    exact ⟨N, (Nat.size_le.mp hN).le, he⟩

def OwnPrefixes : Prop :=
  ∀ f : NumFun, PT f → ∀ a, ∃ m > a, ∀ N, Nat.size N ≤ f ![m] → ¬ ErrSAT2 m N

theorem independent_own :
    IndependentHere ↔ (∀ m, ∃ N, ErrSAT2 m N) ∧ OwnPrefixes := by
  constructor
  · intro h
    obtain ⟨hard, hp⟩ := independence_iff.mp h
    refine ⟨hard, fun f hf a ↦ ?_⟩
    obtain ⟨g, hg, hfg⟩ := majorant hf
    obtain ⟨k, m, ha, hm, hs⟩ := hp g hg a
    exact ⟨m, ha, fun N hN ↦ hs N (hN.trans (hfg k m hm))⟩
  · rintro ⟨hard, hp⟩
    unfold IndependentHere
    rw [positive_iff, neg_own_length]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨N, he⟩ := hard m
      exact hm N he
    · rintro ⟨f, hf, hb⟩
      obtain ⟨m, _, h⟩ := hp f hf 0
      obtain ⟨N, hN, he⟩ := hb m
      exact h N hN he

end PNPProvability

#print axioms PNPProvability.majorant
#print axioms PNPProvability.pointwise_iff
#print axioms PNPProvability.neg_own_length
#print axioms PNPProvability.independent_own
