import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace09 : List (List ℕ × ℚ) :=
  [([10], 443287 / 438276923177),
   ([8, 2], 390239421 / 186267692350225),
   ([7, 3], 153582 / 95277591995),
   ([6, 4], 24710019529 / 17211134773160790),
   ([6, 2, 2], 18928240851 / 4097889231704950),
   ([5, 5], 14846345 / 10690145821839),
   ([5, 3, 2], 29722209 / 8098595319575),
   ([4, 4, 2], 21171966803 / 6146833847557425)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace09_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace09) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace09, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace09_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
