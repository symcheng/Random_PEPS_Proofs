import StarRoot
import BlackSingleWitnessChecked

/-! A single black receiver at a white center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem blackSingleWitness : Nonempty (IsolatedStarWitness false 0) := by
  refine witnessOfCheckedRoot false 0 blackSingleWitnessTable_checked
    blackSingleWitnessTable_root ?_ ?_ ?_
  · decide +kernel
  · decide
  · have ht : roundDown (starPrice true 0) = 186099557 := by decide +kernel
    exact lt_of_lt_of_eq (by decide) ht.symm

#print axioms blackSingleWitnessTable_checked
#print axioms blackSingleWitnessTable_root
#print axioms blackSingleWitness

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``blackSingleWitness "blackSingle" 1261

end PEPSProofs.ReadoutBorn.CheckerboardStar
