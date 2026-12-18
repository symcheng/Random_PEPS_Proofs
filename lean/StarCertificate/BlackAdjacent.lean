import StarRoot
import BlackAdjacentWitnessChecked

/-! Two adjacent black receivers at a white center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem blackAdjacentWitness : Nonempty (IsolatedStarWitness false 2) := by
  refine witnessOfCheckedRoot false 2 blackAdjacentWitnessTable_checked
    blackAdjacentWitnessTable_root ?_ ?_ ?_
  · decide +kernel
  · decide
  · have ht : roundDown (starPrice true 2) = 548654507 := by decide +kernel
    exact lt_of_lt_of_eq (by decide) ht.symm

#print axioms blackAdjacentWitnessTable_checked
#print axioms blackAdjacentWitnessTable_root
#print axioms blackAdjacentWitness

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``blackAdjacentWitness "blackAdjacent" 664

end PEPSProofs.ReadoutBorn.CheckerboardStar
