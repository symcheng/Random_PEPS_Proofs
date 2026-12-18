import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace13 : List (List ℕ × ℚ) :=
  [([12], 636652944299151418184 / 21145395971748449078543091668775),
   ([10, 2], 534107783432815345309101 / 2755949941651214529903449614163675),
   ([9, 3], 96112191381484718073844 / 551189988330242905980689922832735),
   ([8, 4], 472288085724004751658 / 2867793903903449042563423115675),
   ([8, 2, 2], 10627994072026599845982119 / 8267849824953643589710348842491025),
   ([7, 5], 141511167191156977577524 / 885619868890165568036389426573945),
   ([7, 3, 2], 296208725316664228657813 / 252898935822111450979375376358549),
   ([6, 6], 87319504864478547166862924 / 551741178318573148886670612755567735)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace13_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace13) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace13, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace13_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
