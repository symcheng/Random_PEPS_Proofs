import PEPSProofs.CheckerboardDimerWickEmit

namespace PEPSProofs.ReadoutBorn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
def sixWick6x24 : WickTree := wickTree% 6 24 24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sixWick6x24_checked :
    sixWick6x24.all (WickTree.check 6 24 sixWick6x24) = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
