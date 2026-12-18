import PEPSProofs.ReadoutWickEightJucysStageData7
import PEPSProofs.ReadoutWickEightSixRowCompute

/-! Check the two integer inequalities at each of the 148 representatives
using the final table entries. -/

namespace PEPSProofs.ReadoutBorn

def wickEightJucysFinalCheck (i : Fin wickEightSixData.size) : Bool :=
  wickEightSixRowInequalities (wickEightSixNumerator i)
    (wickEightJucysPackedRead wickEightJucysStageTable7 (wickEightPermCode (wickEightSixRepresentative i)))

set_option maxRecDepth 16000 in
private theorem finalChecks : (List.finRange wickEightSixData.size).all wickEightJucysFinalCheck = true := by
  decide +kernel

theorem wickEightJucysFinalCheck_true (i : Fin wickEightSixData.size) : wickEightJucysFinalCheck i = true :=
  List.all_eq_true.mp finalChecks i (List.mem_finRange i)

end PEPSProofs.ReadoutBorn
