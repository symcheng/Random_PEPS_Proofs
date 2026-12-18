import StarRoot
import BlackTripleWitnessChecked

/-! Three black receivers at a white center. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

theorem blackTripleWitness : Nonempty (IsolatedStarWitness false 3) := by
  refine witnessOfCheckedRoot false 3 blackTripleWitnessTable_checked
    blackTripleWitnessTable_root ?_ ?_ ?_
  · decide +kernel
  · decide
  · have ht : roundDown (starPrice true 3) = 493800240 := by decide +kernel
    exact lt_of_lt_of_eq (by decide) ht.symm

#print axioms blackTripleWitnessTable_checked
#print axioms blackTripleWitnessTable_root
#print axioms blackTripleWitness

set_option maxHeartbeats 15000000 in
run_cmd auditStarWitness ``blackTripleWitness "blackTriple" 928

end PEPSProofs.ReadoutBorn.CheckerboardStar
