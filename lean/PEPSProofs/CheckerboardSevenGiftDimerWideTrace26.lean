import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace26 : List (List ℕ × ℚ) :=
  [([15], 61985928224257017706 / 1005720330032842347503175386186765),
   ([13, 2], 8670889137709407438142834 / 22873097465936933509264717808045596395),
   ([12, 3], 12868251316711173232906052 / 38121829109894889182107863013409327325),
   ([11, 4], 563791225658889935172884 / 1795210789108623590293168064343375525),
   ([11, 2, 2], 1545732507382969290025472416 / 648071094868213116095833671227958564525)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace26_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace26) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace26, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace26_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
