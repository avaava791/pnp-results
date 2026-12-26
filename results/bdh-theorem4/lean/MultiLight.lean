/- The lightweight endpoint. No import of GoodsteinPA.Internal. -/
import CatalogueBridge
import RawCombinators
import Generic

namespace MultiBridge
open PNPProvability FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

theorem fail_pr : PrimrecPred fun p : ℕ × ℕ => Errors fail p.1 p.2 :=
  (ok_pr.comp (result_pr.comp (desc_pr.comp Primrec.fst) (input_pr.comp Primrec.snd))
    (sat_pr.comp Primrec.snd)).not

theorem exact_statement : PNP.Statement ↔ ∃ m, ∀ N, ¬ Errors fail m N := by
  rw [catalogue_exact]
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, fun N => h (TypedCNF.decode N)⟩
  · rintro ⟨m, h⟩
    refine ⟨m, fun φ => ?_⟩
    simpa only [Errors, TypedCNF.decode_encode] using h (TypedCNF.encode φ)

/-- The sentence to which *all* subsequent claims apply. -/
noncomputable def multiA : Sentence ℒₒᵣ := sentenceAOf (Errors fail) fail_pr

theorem multi_meaning : (ℕ↓[ℒₒᵣ] ⊧ multiA) ↔ PNP.Statement :=
  (models fail fail_pr).trans exact_statement.symm

theorem positive_multi : (PAall ⊢ multiA) ↔ PNP.Statement :=
  (positive fail fail_pr).trans exact_statement.symm

theorem negative_condition : (PAall ⊢ ∼multiA) ↔ BDHCondition (BitErrors fail) :=
  negative fail fail_pr

theorem envelope_suffices : Envelope fail → (PAall ⊢ ∼multiA) := reverse fail fail_pr

theorem no_both : ¬ ((PAall ⊢ multiA) ∧ (PAall ⊢ ∼multiA)) := by
  rintro ⟨hp, hn⟩
  obtain ⟨m, hm⟩ := catalogue_exact.mp (positive_multi.mp hp)
  obtain ⟨_,φ,_,bad⟩ := (negative_condition.mp hn).forall_exists m
  exact hm φ bad

end MultiBridge
