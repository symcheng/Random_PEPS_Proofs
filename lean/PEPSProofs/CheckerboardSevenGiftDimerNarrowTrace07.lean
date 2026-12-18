import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace07 : List (List ℕ × ℚ) :=
  [([8], 20449 / 1428071825),
   ([6, 2], 1928819 / 59979016650),
   ([5, 3], 2802711 / 109961530525),
   ([4, 4], 7883441 / 329884591575),
   ([4, 2, 2], 1285466 / 15708790075),
   ([3, 3, 2], 2254707 / 31417580150),
   ([2, 2, 2, 2], 13757789 / 47126370225)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace07_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace07) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace07, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace07_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
