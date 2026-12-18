import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace03 : List (List ℕ × ℚ) :=
  [([4], 137119752 / 157063999685),
   ([2, 2], 7693621 / 1013316127)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace03_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace03) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace03, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace03_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
