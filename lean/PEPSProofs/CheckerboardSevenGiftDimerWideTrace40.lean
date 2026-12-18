import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace40 : List (List ℕ × ℚ) :=
  [([8, 3, 3, 2], 8264598344474091594232502611619 / 5229164037703499111987986596623069160726950),
   ([8, 2, 2, 2, 2], 3226573199387349692475705432239247 / 257797787058782506221007739213517309623838635),
   ([7, 7, 2], 281556331795358524244945508134 / 1201294441094047093294537461386380753139975),
   ([7, 6, 3], 9664697067896220209113521501003 / 44447894320479742451897886071296087866179075)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace40_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace40) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace40, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace40_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
