import MultiLight
import CatalogueRows
import Controls

-- The endpoints are checked at their closed types before dependency inspection.
open PNPProvability MultiBridge FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
example : (PAall ⊢ multiA) ↔ PNP.Statement := positive_multi
example : Envelope fail → (PAall ⊢ ∼multiA) := envelope_suffices
example : (PAall ⊢ ∼multiA) ↔ BDHCondition (BitErrors fail) := negative_condition

#print axioms MultiBridge.desc_onto
#print axioms MultiBridge.probe_cons
#print axioms MultiBridge.one_tick
#print axioms MultiBridge.timeout
#print axioms MultiBridge.wrong_bit
#print axioms MultiBridge.beyond_left
#print axioms MultiBridge.erase
#print axioms MultiBridge.no_write
#print axioms MultiBridge.input_boundaries
#print axioms MultiBridge.probe_pr
#print axioms MultiBridge.desc_pr
#print axioms MultiBridge.canon_pr
#print axioms MultiBridge.shift_pr
#print axioms MultiBridge.read_pr
#print axioms MultiBridge.write_pr
#print axioms MultiBridge.symbol_pr
#print axioms MultiBridge.move_pr
#print axioms MultiBridge.read_all_pr
#print axioms MultiBridge.change_pr
#print axioms MultiBridge.init_pr
#print axioms MultiBridge.fetch_pr
#print axioms MultiBridge.act_pr
#print axioms MultiBridge.step_pr
#print axioms MultiBridge.power_pr
#print axioms MultiBridge.result_pr
#print axioms MultiBridge.ok_pr
#print axioms MultiBridge.canon_iff
#print axioms MultiBridge.shift_value
#print axioms MultiBridge.move_eq
#print axioms MultiBridge.input_eq
#print axioms MultiBridge.empty_rel
#print axioms MultiBridge.read_eq
#print axioms MultiBridge.write_rel
#print axioms MultiBridge.map_range_get
#print axioms MultiBridge.init_rel
#print axioms MultiBridge.read_all_eq
#print axioms MultiBridge.act_rel
#print axioms MultiBridge.step_rel
#print axioms MultiBridge.run_rel
#print axioms MultiBridge.ok_spec
#print axioms MultiBridge.sign_encode
#print axioms MultiBridge.next_val
#print axioms MultiBridge.action_instr
#print axioms MultiBridge.key_inj
#print axioms MultiBridge.lookup_agrees
#print axioms MultiBridge.machine_eq
#print axioms MultiBridge.check_eq
#print axioms MultiBridge.catalogue_exact
#print axioms MultiBridge.old_to_new
#print axioms MultiBridge.new_to_old
#print axioms MultiBridge.decode_pr
#print axioms MultiBridge.input_pr
#print axioms MultiBridge.sat_pr
#print axioms MultiBridge.transfer
#print axioms MultiBridge.envelope_iff
#print axioms MultiBridge.models
#print axioms MultiBridge.positive
#print axioms MultiBridge.negative
#print axioms MultiBridge.reverse
#print axioms MultiBridge.fail_pr
#print axioms MultiBridge.exact_statement
#print axioms MultiBridge.multi_meaning
#print axioms MultiBridge.positive_multi
#print axioms MultiBridge.negative_condition
#print axioms MultiBridge.envelope_suffices
#print axioms MultiBridge.no_both
