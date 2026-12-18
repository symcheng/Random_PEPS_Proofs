import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace41 : List (List ℕ × ℚ) :=
  [([7, 5, 4], 198940351084367915526051958924 / 941249526786629840157837587392152448930851),
   ([7, 5, 2, 2], 843122216276505996748778437120 / 528569554081380721049596483010007531381589),
   ([7, 4, 3, 2], 14305191745853643512621220062763 / 9480575796889030938493454923794456414669775),
   ([7, 3, 3, 3], 34296755027018616327290845434469 / 23603364570185794267559567086136543211695095)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace41_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace41) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace41, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace41_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
