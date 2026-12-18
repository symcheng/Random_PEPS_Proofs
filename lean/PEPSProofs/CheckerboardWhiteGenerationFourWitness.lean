import PEPSProofs.CheckerboardWhiteGenerationCertificate

/-! The exact numerical witness for the fourth white generation row. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- This three-arm cut sees the two diagonal neighbours in a four-white
king clique. The third neighbour is outside the visible outer list. -/
theorem whiteFour_price_witness :
    (generationOuterPositions 0)[2]? = some (1,-1) ∧
    (generationOuterPositions 0)[6]? = some (-1,-1) ∧
    (0,-2) ∉ generationOuterPositions 0 ∧
    generationLocalPrice 0 3 [0,0,1,0,0,0,1] = some 9719839789916 := by
  decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
