import StarRoot
import AdjacentWitnessChecked

/-! The two adjacent white receivers at a black center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem whiteAdjacentWitness : Nonempty (IsolatedStarWitness true 2) := by
  refine witnessOfCheckedRoot true 2 adjacentWitnessTable_checked
    adjacentWitnessTable_root ?_ ?_ ?_
  · decide +kernel
  · decide
  · have ht : roundDown (starPrice false 2) = 338386069 := by decide +kernel
    exact lt_of_lt_of_eq (by decide) ht.symm

#print axioms adjacentWitnessTable_checked
#print axioms adjacentWitnessTable_root
#print axioms whiteAdjacentWitness

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``whiteAdjacentWitness "adjacent" 370

end PEPSProofs.ReadoutBorn.CheckerboardStar
