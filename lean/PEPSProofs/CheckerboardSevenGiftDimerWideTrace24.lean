import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace24 : List (List ℕ × ℚ) :=
  [([5, 3, 2, 2, 2], 47524123445317712897961562041 / 59530954643808209435531265037529834345),
   ([4, 4, 4, 2], 67739773416647625265405170568 / 670495700226974815614720649471140521775),
   ([4, 4, 3, 3], 856996455135479819616805009217 / 8826111101538521485876591903390292831150),
   ([4, 4, 2, 2, 2], 13002388021523819315352009198739 / 16609136345622490432513222945470823782255),
   ([4, 3, 3, 2, 2], 41608074623122896699822159058049 / 55363787818741634775044076484902745940850)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace24_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace24) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace24, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace24_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
