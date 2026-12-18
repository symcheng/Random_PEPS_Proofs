import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace23 : List (List ℕ × ℚ) :=
  [([6, 2, 2, 2, 2], 6204250642828547408464910294213 / 7221363628531517579353575193682966861850),
   ([5, 5, 4], 6056340392912777134823403209 / 425875290913397190577262126806944199545),
   ([5, 5, 2, 2], 3103026368956405991802223391011 / 28420077746954039184522625928916742916303),
   ([5, 4, 3, 2], 79070421472956620057654312904 / 768110209377136194176287187268020078819),
   ([5, 3, 3, 3], 28114872113881691522503873519349 / 284200777469540391845226259289167429163030)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace23_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace23) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace23, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace23_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
