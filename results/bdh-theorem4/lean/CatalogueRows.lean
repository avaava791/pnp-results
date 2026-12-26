/-
  Row-by-row comparison with the old PNP.test. This is stronger than
  preserving the existence of a correct row. It supplies no uniform
  bound on the indices of the witnesses.
-/
import CatalogueBridge

namespace MultiBridge
open Turing
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem old_to_new (a : ℕ) :
    ∃ m, ∀ x, PNP.test a x = false ↔ fail m (PNP.formula x) := by
  unfold PNP.test
  generalize PNP.program a = p
  obtain ⟨k,n,u,t,c,d⟩ := p
  cases n with
  | zero => exact Fin.elim0 u
  | succ n =>
    refine ⟨Encodable.encode ((coreOf u t,c,d) : Desc), fun x => ?_⟩
    rw [fail, desc_onto, check_eq]
    simp

private theorem as_table (p : Desc) :
    ∃ q : PNP.Program, ∀ φ,
      PNP.check q φ = true ↔ ok (result p (PNP.encodeCNF φ)) (PNP.satBit φ) := by
  obtain ⟨t,ht⟩ := PNP.table_exists (actual p.1) (Equiv.refl _)
  refine ⟨⟨_,_,(actual p.1).q₀,t,p.2.1,p.2.2⟩, fun φ => ?_⟩
  rw [PNP.check_spec, ok_spec]
  specialize ht (PNP.encodeCNF φ) (PNP.clock p.2.1 p.2.2 (PNP.encodeCNF φ).length)
  simp only [Equiv.refl_apply] at ht
  rw [ht]
  simp [PNP.Ended, Cfg.mapState]

theorem new_to_old (m : ℕ) :
    ∃ a, ∀ x, PNP.test a x = false ↔ fail m (PNP.formula x) := by
  obtain ⟨q,hq⟩ := as_table (desc m)
  refine ⟨PNP.index q, fun x => ?_⟩
  rw [PNP.test, PNP.program_index, fail, ← hq]
  simp

end MultiBridge
