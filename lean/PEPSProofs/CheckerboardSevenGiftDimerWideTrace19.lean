import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace19 : List (List ℕ × ℚ) :=
  [([14], 586874460483902280614 / 1223173374364267719936294388605525),
   ([12, 2], 114070013485111610308155488 / 38121829109894889182107863013409327325),
   ([11, 3], 577360763855374035775443462 / 216023698289404372031944557075986188175),
   ([10, 4], 83671770765883561223317393 / 33495809397682925101582414467961903335),
   ([10, 2, 2], 431831074759704721822076573 / 22572895278095257451091632162912236725)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace19_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace19) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace19, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace19_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
