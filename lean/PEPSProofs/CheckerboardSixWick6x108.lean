import PEPSProofs.CheckerboardDimerWickEmit

namespace PEPSProofs.ReadoutBorn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
def sixWick6x108 : WickTree := wickTree% 6 108 24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sixWick6x108_checked :
    sixWick6x108.all (WickTree.check 6 108 sixWick6x108) = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
