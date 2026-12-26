/-
   Upstream Wainer theorem imported, not postulated.
   The full converse below is conditional on a *separate* majorization
   property. The forward, obstruction, and PA-total criteria are not.
-/
import BDHTheorem4Wainer
import FirstFailure
namespace PNPProvability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic ONote

def OrdinalEnvelope : Prop :=
  ∃ o : ONote, o.NF ∧ ∃ M, ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ fastGrowing o k, ErrSAT2 m N

theorem ordinal_forward (h : PAall ⊢ ∼sentenceA) : OrdinalEnvelope :=
  bdh_d (infinite_iff.mp (negative_sentence.mp h))

/-- Eventual one-sided domination suffices. Totality of the particular
    fast-growing function in PA is not required by this lemma. -/
def DominatedInPA (o : ONote) : Prop :=
  ∃ g : NumFun, PT g ∧ ∃ C, ∀ k ≥ C, fastGrowing o k ≤ g ![k]

theorem supported_reverse (o : ONote) (hp : DominatedInPA o) (M : ℕ)
    (hb : ∀ k, M ≤ k → ∀ m ≤ k, ∃ N ≤ fastGrowing o k, ErrSAT2 m N) :
    PAall ⊢ ∼sentenceA := by
  obtain ⟨g, pg, C, hg⟩ := hp
  refine negative_sentence.mpr (infinite_iff.mpr (bdh_b.mpr
    (eventual_bound pg (max M C) ?_)))
  intro k hk m hm
  obtain ⟨N, hN, he⟩ := hb k ((le_max_left _ _).trans hk) m hm
  exact ⟨N, hN.trans (hg k ((le_max_right _ _).trans hk)), he⟩

theorem full_iff_if_dominated (h : ∀ o : ONote, o.NF → DominatedInPA o) :
    (PAall ⊢ ∼sentenceA) ↔ OrdinalEnvelope := by
  refine ⟨ordinal_forward, ?_⟩
  rintro ⟨o, ho, M, hb⟩
  exact supported_reverse o (h o ho) M hb

/-- An explicit sufficient condition, not asserted for SAT. -/
theorem independent_of_all_levels
    (hard : ∀ m, ∃ N, ErrSAT2 m N)
    (windows : ∀ o : ONote, o.NF → ∀ M : ℕ,
      ∃ k ≥ M, ∃ m ≤ k, ∀ N ≤ fastGrowing o k, ¬ ErrSAT2 m N) :
    IndependentHere := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := positive_iff.mp h
    obtain ⟨N, he⟩ := hard m
    exact hm N he
  · intro h
    obtain ⟨o, ho, M, hb⟩ := ordinal_forward h
    obtain ⟨k, hk, m, hm, hs⟩ := windows o ho M
    obtain ⟨N, hN, he⟩ := hb k hk m hm
    exact hs N hN he

end PNPProvability
#print axioms GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing
#print axioms PNPProvability.wainerStatement_holds
#print axioms PNPProvability.ordinal_forward
#print axioms PNPProvability.supported_reverse
#print axioms PNPProvability.full_iff_if_dominated
#print axioms PNPProvability.independent_of_all_levels
