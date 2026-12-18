import PEPSProofs.CheckerboardDimerWickEmit

namespace PEPSProofs.ReadoutBorn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
def sixWick6x144 : WickTree := wickTree% 6 144 24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sixWick6x144_checked :
    sixWick6x144.all (WickTree.check 6 144 sixWick6x144) = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
