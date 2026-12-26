-- Axiom audit for the declarations whose `#print axioms` lines live inside the modules
-- (those are printed only at build time); they are printed again here with full names.
import InfinitePA
import Recoding
import OwnIndex
import FirstFailure
import WainerBridge
import Omega
import WainerForward
import DiagonalCheck
import Formula
import TypedCNF

-- InfinitePA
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
-- Recoding
#print axioms PNPProvability.Recoding.written_le_tokens
#print axioms PNPProvability.Recoding.written_le_half
#print axioms PNPProvability.Recoding.reencode_le
#print axioms PNPProvability.Recoding.decode_section2
#print axioms PNPProvability.Recoding.section2_rightInverse
#print axioms PNPProvability.Recoding.size_section2
#print axioms PNPProvability.Recoding.section2_shortest
#print axioms PNPProvability.Recoding.normalize_spec
-- OwnIndex
#print axioms PNPProvability.majorant
#print axioms PNPProvability.pointwise_iff
#print axioms PNPProvability.neg_own_length
#print axioms PNPProvability.independent_own
-- FirstFailure
#print axioms PNPProvability.scan_pr
#print axioms PNPProvability.scan_spec
#print axioms PNPProvability.scan_first
#print axioms PNPProvability.scan_total
#print axioms PNPProvability.first_failure_iff
#print axioms PNPProvability.actual_first_failure
-- WainerBridge
#print axioms GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing
#print axioms PNPProvability.wainerStatement_holds
#print axioms PNPProvability.ordinal_forward
#print axioms PNPProvability.supported_reverse
#print axioms PNPProvability.full_iff_if_dominated
#print axioms PNPProvability.independent_of_all_levels
-- Omega
#print axioms PNPProvability.OmegaStage.levelInduction
#print axioms PNPProvability.OmegaStage.computes
#print axioms PNPProvability.OmegaStage.diagonal
#print axioms PNPProvability.OmegaStage.omega_normal
#print axioms PNPProvability.OmegaStage.omega_repr
#print axioms PNPProvability.OmegaStage.graphMeaning
#print axioms PNPProvability.OmegaStage.omega_functional
#print axioms PNPProvability.OmegaStage.pa_total
#print axioms PNPProvability.OmegaStage.omega_total
#print axioms PNPProvability.OmegaStage.condition_at_omega
#print axioms PNPProvability.OmegaStage.reverse_at_omega
#print axioms PNPProvability.OmegaStage.condition_at_omega_len
#print axioms PNPProvability.OmegaStage.reverse_at_omega_len
-- WainerForward
#print axioms PNPProvability.WainerRecheck.via_upstream
#print axioms PNPProvability.WainerRecheck.via_bridge
-- DiagonalCheck
#print axioms PNPProvability.Boundary.no_diagonal_bound
#print axioms PNPProvability.Boundary.no_diagonal_total
#print axioms PNPProvability.Boundary.tower_pr
#print axioms PNPProvability.Boundary.diagonal_computable
#print axioms PNPProvability.Boundary.diagonal_code
#print axioms PNPProvability.Boundary.late_pr
#print axioms PNPProvability.Boundary.late_large
#print axioms PNPProvability.Boundary.late_exists
#print axioms PNPProvability.Boundary.splice_pr
#print axioms PNPProvability.Boundary.agrees
#print axioms PNPProvability.Boundary.independent_control
#print axioms PNPProvability.Boundary.positive_control
#print axioms PNPProvability.Boundary.negative_control
-- Formula
#print axioms PNP.encode_inj
#print axioms PNP.satBit_true
#print axioms PNP.formula_onto
-- TypedCNF
#print axioms PNPProvability.TypedCNF.pack_unpack
#print axioms PNPProvability.TypedCNF.unpack_pack
#print axioms PNPProvability.TypedCNF.raw_typed
#print axioms PNPProvability.TypedCNF.typed_raw
#print axioms PNPProvability.TypedCNF.decode_encode
#print axioms PNPProvability.TypedCNF.sat_typed
#print axioms PNPProvability.TypedCNF.sat_decode
#print axioms PNPProvability.TypedCNF.sat_encode
#print axioms PNPProvability.TypedCNF.encode_bounds
#print axioms PNPProvability.TypedCNF.decode_bound
