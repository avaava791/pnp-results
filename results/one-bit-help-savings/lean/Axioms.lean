import DeltaPlain

-- Statements of the main theorems (compare with README.md).
#check @DeltaPlain.circuits
#check @LimitRate.minimax
#check @DeltaResult.witness
#check @DeltaResult.fourth
#check @DeltaLimit.limit
#check @DeltaLimit.no_gap
#print DeltaLimit.TendsToOne
#print Cone.Circuit
#print Cone.eval

#print axioms DeltaPlain.circuits
#print axioms DeltaPlain.saving_cap
#print axioms DeltaPlain.conjunction
#print axioms LimitRate.minimax
#print axioms DeltaResult.witness
#print axioms DeltaResult.fourth
#print axioms DeltaResult.direct
#print axioms DeltaLimit.quantitative
#print axioms DeltaLimit.modulus
#print axioms DeltaLimit.limit
#print axioms DeltaLimit.no_gap
#print axioms DeltaErase.erase
#print axioms DeltaReduce.lower
#print axioms DeltaCoeff.extract
#print axioms DeltaFloor.lower
#print axioms DeltaThree.three
#print axioms DeltaDescent.found
#print axioms DeltaWeight.lift
#print axioms LiftRate.weighted
#print axioms LiftRate.backward
