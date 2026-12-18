import PEPSProofs.ReadoutWickEightJucysBaseAllowed
import PEPSProofs.ReadoutWickEightJucysBaseZero

/-! The complete D=6 seed table is certified on every eight-label permutation. -/

namespace PEPSProofs.ReadoutBorn

/-- The concrete initial table of both Jucys–Murphy computations gives exactly
the two D=6 seed weights on all actual permutation codes. -/
theorem wickEightJucysBaseTable_eq_seed (s : WickEightSpin) :
    wickEightJucysPackedRead wickEightJucysBaseTable (wickEightPermCode s) =
      wickEightJucysPackedSeed wickEightSixWeight s :=
  wickEightJucysBase_correct _ wickEightJucysBaseAllOrbits wickEightJucysBaseAllZeros s

end PEPSProofs.ReadoutBorn
