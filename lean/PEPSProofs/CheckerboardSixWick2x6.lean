import PEPSProofs.CheckerboardDimerWickEmit

namespace PEPSProofs.ReadoutBorn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
def sixWick2x6 : WickTree := wickTree% 2 6 24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sixWick2x6_checked :
    sixWick2x6.all (WickTree.check 2 6 sixWick2x6) = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
