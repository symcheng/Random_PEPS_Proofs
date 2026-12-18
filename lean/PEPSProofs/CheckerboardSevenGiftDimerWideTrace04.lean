import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace04 : List (List ℕ × ℚ) :=
  [([5], 528304273 / 5591478388786),
   ([3, 2], 10475280123 / 13978695971965)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace04_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace04) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace04, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace04_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
