import StarRoot
import BlackOppositeWitnessChecked

/-! Two opposite black receivers at a white center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem blackOppositeWitness : Nonempty (IsolatedStarWitness false 1) := by
  refine witnessOfCheckedRoot false 1 blackOppositeWitnessTable_checked
    blackOppositeWitnessTable_root ?_ ?_ ?_
  · decide +kernel
  · decide
  · have ht : roundDown (starPrice true 1) = 540178103 := by decide +kernel
    exact lt_of_lt_of_eq (by decide) ht.symm

#print axioms blackOppositeWitnessTable_checked
#print axioms blackOppositeWitnessTable_root
#print axioms blackOppositeWitness

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``blackOppositeWitness "blackOpposite" 609

end PEPSProofs.ReadoutBorn.CheckerboardStar
