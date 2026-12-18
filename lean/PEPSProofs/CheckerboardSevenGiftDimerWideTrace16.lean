import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace16 : List (List ℕ × ℚ) :=
  [([13], 448645301632196520379638 / 118759592242663206174790850509063325),
   ([11, 2], 20695649272552930365274156 / 865248457767974787844904767994604225),
   ([10, 3], 426629510770932381737417879 / 19900714528663420120432809663875897175),
   ([9, 4], 1736522722837253958605253387 / 86236429624208153855208841876795554425),
   ([9, 2, 2], 13420484959923528584522344709 / 86236429624208153855208841876795554425),
   ([8, 5], 178169987357563284294849 / 9181413854054634426958620375490610),
   ([8, 3, 2], 187176483426981026522922763 / 1326714301910894674695520644258393145),
   ([7, 6], 657703392728257404105711057 / 34494571849683261542083536750718221770)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace16_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace16) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace16, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace16_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
