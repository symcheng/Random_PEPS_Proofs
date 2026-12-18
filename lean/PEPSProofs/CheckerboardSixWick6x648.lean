import PEPSProofs.CheckerboardDimerWickEmit

namespace PEPSProofs.ReadoutBorn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
def sixWick6x648 : WickTree := wickTree% 6 648 24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sixWick6x648_checked :
    sixWick6x648.all (WickTree.check 6 648 sixWick6x648) = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
