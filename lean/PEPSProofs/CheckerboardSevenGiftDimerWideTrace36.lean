import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace36 : List (List ℕ × ℚ) :=
  [([12, 2, 2], 1604531594023392122087526664864 / 5325352673848546754516193707932189162011225),
   ([11, 5], 7883093847732707682844926394 / 208117230932012172015575386287005093687795),
   ([11, 3, 2], 9684884363243052577618581522 / 35882281195174512416478514877069843739275),
   ([10, 6], 163435975872239934927885107576 / 4477877194569423184980283311401045080314815)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace36_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace36) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace36, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace36_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
