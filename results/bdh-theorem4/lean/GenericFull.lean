/- The necessary direction additionally imports the full Wainer theorem. -/
import Generic
import BDHOrdinal

namespace MultiBridge
open PNPProvability FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

theorem negative_iff_envelope (fail : ℕ → PNP.Formula → Prop)
    (h : PrimrecPred fun p : ℕ × ℕ => Errors fail p.1 p.2) :
    (PAall ⊢ ∼sentenceAOf (Errors fail) h) ↔ Envelope fail :=
  (negative fail h).trans
    ((codeBound_iff_condition (BitErrors fail)).symm.trans (envelope_iff fail).symm)

end MultiBridge
