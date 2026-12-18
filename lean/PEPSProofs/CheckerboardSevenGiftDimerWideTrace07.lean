import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace07 : List (List ℕ × ℚ) :=
  [([8], 29234945475593 / 209265398117371387185),
   ([6, 2], 956202540617371 / 976571857881066473530),
   ([5, 3], 4845438622024501 / 5371145218345865604415),
   ([4, 4], 947619206754533 / 1074229043669173120883),
   ([4, 2, 2], 303613546850614 / 41853079623474277437),
   ([3, 3, 2], 966725074814499 / 139510265411580924790),
   ([2, 2, 2, 2], 46742872945693717 / 767306459763695086345)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace07_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace07) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace07, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace07_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
