import StarRoot
import SingleWitnessChecked

/-! The single white receiver at a black center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem whiteSingleWitness : Nonempty (IsolatedStarWitness true 0) := by
  refine witnessOfCheckedRoot true 0 singleWitnessTable_checked
    singleWitnessTable_root ?_ ?_ ?_
  · decide +kernel
  · decide
  · have ht : roundDown (starPrice false 0) = 287830144 := by decide +kernel
    exact lt_of_lt_of_eq (by decide) ht.symm

#print axioms singleWitnessTable_checked
#print axioms singleWitnessTable_root
#print axioms whiteSingleWitness

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``whiteSingleWitness "single" 221

end PEPSProofs.ReadoutBorn.CheckerboardStar
