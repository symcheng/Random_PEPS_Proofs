import StarRoot
import TripleWitnessChecked

/-! The three white receivers at a black center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem whiteTripleWitness : Nonempty (IsolatedStarWitness true 3) := by
  refine witnessOfCheckedRoot true 3 tripleWitnessTable_checked
    tripleWitnessTable_root ?_ ?_ ?_
  · decide +kernel
  · decide
  · have ht : roundDown (starPrice false 3) = 167741577 := by decide +kernel
    exact lt_of_lt_of_eq (by decide) ht.symm

#print axioms tripleWitnessTable_checked
#print axioms tripleWitnessTable_root
#print axioms whiteTripleWitness

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``whiteTripleWitness "triple" 1402

end PEPSProofs.ReadoutBorn.CheckerboardStar
