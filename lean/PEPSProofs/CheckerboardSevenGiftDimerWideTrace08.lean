import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace08 : List (List ℕ × ℚ) :=
  [([9], 2511225933343 / 151819994712602771095),
   ([7, 2], 11379813843982346 / 100656656494455637235985),
   ([6, 3], 6932981335280847 / 67104437662970424823990),
   ([5, 4], 20080094736202999 / 201313312988911274471970),
   ([5, 2, 2], 9170777055010365 / 11356135604502687277906),
   ([4, 3, 2], 30008230269219050 / 39746474615759405472671),
   ([3, 3, 3], 9541166299594169 / 13214940409331771640530),
   ([3, 2, 2, 2], 208593893177636589 / 33552218831485212411995)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace08_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace08) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace08, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace08_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
