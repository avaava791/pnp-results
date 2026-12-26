import PspaceBridge

/-! Axiom audit: every theorem listed in EXPECTED_THEOREMS.txt, including the three
cslib-frontier theorems the main result relies on. Expected output: only
`propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms PspaceBridge.Stage3.pspace_bridge_final
#print axioms PspaceBridge.Stage3.bpp_of_pv_proves_circuits_of_checker
#print axioms PspaceBridge.Stage3.bpp_of_pv_proves_circuits
#print axioms PspaceBridge.Stage3.bpp_of_pv_proves_circuits_pspace
#print axioms PspaceBridge.Stage3.bpp_of_pv_proves_circuits_pspace_regular
#print axioms PspaceBridge.Stage3.exists_reductions_of_mem_PSPACE
#print axioms PspaceBridge.Stage3.exists_regular_reductions_of_mem_PSPACE
#print axioms PspaceBridge.Stage3.pv_hypothesis_true_of_circuits
#print axioms PspaceBridge.Stage3.circuits_of_phi_true
#print axioms PspaceBridge.Stage3.circuits_of_mem_PPoly
#print axioms PspaceBridge.Stage3.mem_of_chk_coins_all
#print axioms PspaceBridge.Stage3.phi_isQF
#print axioms PspaceBridge.Stage3.phi_realize
#print axioms PspaceBridge.Stage3.psiFun_polytime
#print axioms PspaceBridge.term_polytime
#print axioms PspaceBridge.encTup_tuple
#print axioms PspaceBridge.subset_pvTrue
#print axioms PspaceBridge.pvTrue_models_of_subset
#print axioms PspaceBridge.pv_kpt_polytime
#print axioms PspaceBridge.pv_kpt_honest
#print axioms PspaceBridge.pv_studentGuarantee
#print axioms PspaceBridge.pv_stops_within
#print axioms PspaceLean.stops_within
#print axioms Cslib.Logic.FO.kpt_student_teacher_witnessing_iff
#print axioms Cslib.Complexity.QBFProtocol.exists_checker_anchoredLanguage
#print axioms Cslib.Complexity.QBFProtocol.anchoredLanguage_pspaceHard
