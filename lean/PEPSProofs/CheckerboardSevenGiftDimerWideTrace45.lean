import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace45 : List (List ℕ × ℚ) :=
  [([5, 5, 2, 2, 2], 872373046434362803515191344101203 / 80006209776863536413416194928332958159122335),
   ([5, 4, 4, 3], 11210622695311759131009453195069 / 8246958705245638960954547536119997025772985),
   ([5, 4, 3, 2, 2], 274799493799233610557538764660392 / 26668736592287845471138731642777652719707445),
   ([5, 3, 3, 3, 2], 97680366716447476184985742365 / 9849948879884707468564628492253980690566)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace45_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace45) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace45, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace45_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
