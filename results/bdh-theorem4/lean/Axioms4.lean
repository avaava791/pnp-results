import BDHMain

open PNPProvability

-- PA₁ and the abstract theorem
#print axioms PNPProvability.pa1Provable_iff
#print axioms PNPProvability.PA1Provable.sound
#print axioms PNPProvability.condition_of_pa1Provable
#print axioms PNPProvability.pa1Provable_of_condition
#print axioms PNPProvability.pa1Provable_exists_forall_not
#print axioms PNPProvability.BDHCondition.forall_exists
-- generic instantiation for a primitive recursive error relation
#print axioms PNPProvability.errSigma_spec
#print axioms PNPProvability.errPi_spec
#print axioms PNPProvability.errPi_imp_errSigma
#print axioms PNPProvability.bdh_a_of
#print axioms PNPProvability.bdh_b_of
#print axioms PNPProvability.bdh_c_of
#print axioms PNPProvability.not_both_of
#print axioms PNPProvability.pa1Provable_D_of_any_definition
#print axioms PNPProvability.condition_iff_provablyTotal_bound
#print axioms PNPProvability.condition_iff_conditionLen
#print axioms PNPProvability.condition_of_primrec_eventual_bound
-- the corrected encoding
#print axioms PNPProvability.errSAT2_primrec
#print axioms PNPProvability.not_errSAT2_nil_of_unsat
#print axioms PNPProvability.errSAT2_nil_zero
#print axioms PNPProvability.cnf2_encode2
#print axioms PNPProvability.satisfiable_cnf2_encode2
#print axioms PNPProvability.size_encode2
#print axioms PNPProvability.length_cnfTokens
-- the old encoding
#print axioms PNPProvability.cnfOfNat_length_le
#print axioms PNPProvability.pa1Provable_D_of_errSATDef
#print axioms PNPProvability.bdh_a_errSATDef
-- Theorem 4 for ErrSAT2
#print axioms PNPProvability.bdh_a
#print axioms PNPProvability.bdh_b
#print axioms PNPProvability.bdh_c
#print axioms PNPProvability.not_both
#print axioms PNPProvability.bdh_b_provablyTotal
#print axioms PNPProvability.bdh_b_length
#print axioms PNPProvability.bdh_c_length
