import PEPSProofs.CheckerboardDimerWickEmit

namespace PEPSProofs.ReadoutBorn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
def sixWick6x864 : WickTree := wickTree% 6 864 24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sixWick6x864_checked :
    sixWick6x864.all (WickTree.check 6 864 sixWick6x864) = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
