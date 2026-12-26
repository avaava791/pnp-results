/-
  Maxima of first-error lengths. Infinity is explicit, even for a single
  correct row. All bounds here use the repository's timeout convention.
-/
import ClockBridge

namespace PNPProvability.Rate
open FFL FFL.FirstOrder FFL.Entailment
open ClockBridge WainerPA
open scoped Classical

abbrev Rows := ℕ → ℕ → Prop

def failsBy (E : Rows) (m n : ℕ) := ∃ N, Nat.size N ≤ n ∧ E m N

/-- The first bit length admitting an error, or infinity. -/
noncomputable def first (E : Rows) (m : ℕ) : WithTop ℕ :=
  if h : ∃ n, failsBy E m n then ↑(Nat.find h) else ⊤

/-- Prefix maximum, including the row numbered k. -/
noncomputable def rate (E : Rows) (k : ℕ) : WithTop ℕ :=
  (Finset.range (k+1)).sup (first E)

lemma first_le (E : Rows) (m b : ℕ) :
    first E m ≤ (b : WithTop ℕ) ↔ failsBy E m b := by
  unfold first
  split
  next h =>
    refine (WithTop.coe_le_coe (a := b) (b := Nat.find h)).trans ?_
    constructor
    · intro he
      obtain ⟨N,hN,hf⟩ := Nat.find_spec h
      exact ⟨N,hN.trans he,hf⟩
    · exact Nat.find_min' h
  next h =>
    exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top b)) (fun p ↦ h ⟨_,p⟩)

theorem rate_le (E : Rows) (k b : ℕ) :
    rate E k ≤ (b : WithTop ℕ) ↔ ∀ m ≤ k, ∃ N, Nat.size N ≤ b ∧ E m N := by
  refine (Finset.sup_le_iff (s := Finset.range (k+1)) (f := first E)
    (a := (b : WithTop ℕ))).trans ?_
  simp only [Finset.mem_range, Nat.lt_succ_iff, first_le, failsBy]

theorem rate_top (E : Rows) (k : ℕ) :
    rate E k = ⊤ ↔ ∃ m ≤ k, ∀ N, ¬ E m N := by
  constructor
  · intro h
    by_contra! hn
    have bound (k : ℕ) (H : ∀ m ≤ k, ∃ N, E m N) :
        ∃ b, ∀ m ≤ k, ∃ N, Nat.size N ≤ b ∧ E m N := by
      induction k with
      | zero =>
        obtain ⟨N,he⟩ := H 0 le_rfl
        refine ⟨N.size, fun m hm ↦ ?_⟩
        obtain rfl := Nat.eq_zero_of_le_zero hm
        exact ⟨N,le_rfl,he⟩
      | succ j ih =>
        obtain ⟨b,hb⟩ := ih (fun m hm ↦ H m (Nat.le_succ_of_le hm))
        obtain ⟨x,hx⟩ := H (j+1) le_rfl
        refine ⟨max b x.size, fun m hm ↦ ?_⟩
        rcases hm.lt_or_eq with hm | rfl
        · obtain ⟨N,hN,e⟩ := hb m (Nat.le_of_lt_succ hm)
          exact ⟨N,hN.trans (le_max_left _ _),e⟩
        exact ⟨x,le_max_right _ _,hx⟩
    obtain ⟨b,hb⟩ := bound k hn
    have hh := (rate_le E k b).mpr hb
    rw [h] at hh
    exact (not_le_of_gt (WithTop.coe_lt_top b)) hh
  · rintro ⟨m,hm,h⟩
    apply top_unique
    have ht : first E m = ⊤ := by simp [first, failsBy, h]
    rw [← ht]
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

def Dominated (E : Rows) : Prop :=
  ∃ a : Index, ∃ M : ℕ, ∀ k ≥ M, rate E k ≤ (level a k : WithTop ℕ)

theorem dominated_iff (E : Rows) : Dominated E ↔ LengthBound E := by
  rw [length_index]
  simp only [Dominated, rate_le]

/-- Literal maximum-of-minima criterion with the original indexing. -/
theorem negative_rate :
    (PAall ⊢ ∼sentenceA) ↔ Dominated ErrSAT2 :=
  ordinal_length_iff.trans (dominated_iff _).symm

theorem positive_rate : (PAall ⊢ sentenceA) ↔ ∃ k, rate ErrSAT2 k = ⊤ := by
  rw [positive_iff]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,(rate_top _ _).mpr ⟨m,le_rfl,h⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨m,_,he⟩ := (rate_top _ _).mp h
    exact ⟨m,he⟩

theorem negative_rate_log : (PAall ⊢ ∼sentenceA) ↔ Dominated LogError :=
  ordinal_length_iff.trans (length_log_iff.symm.trans (dominated_iff _).symm)

theorem decision_rate :
    DecidedHere ↔ WithinPoly ∨ Dominated LogError :=
  or_congr (positive_iff.trans correct_iff_poly) negative_rate_log

theorem independent_rate :
    IndependentHere ↔ (∀ k, rate ErrSAT2 k ≠ ⊤) ∧
      ∀ a : Index, ∀ M, ∃ k ≥ M, (level a k : WithTop ℕ) < rate ErrSAT2 k := by
  unfold IndependentHere
  rw [positive_rate, negative_rate]
  unfold Dominated
  push Not
  rfl

end PNPProvability.Rate
