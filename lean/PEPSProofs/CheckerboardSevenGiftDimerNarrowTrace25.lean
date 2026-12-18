import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace25 : List (List ℕ × ℚ) :=
  [([4, 2, 2, 2, 2, 2], 51010468550002 / 211051540155884187375),
   ([3, 3, 3, 3, 2], 96904128152 / 1652678727146606335),
   ([3, 3, 2, 2, 2, 2], 368761260857569 / 1735312663503936651750),
   ([2, 2, 2, 2, 2, 2, 2], 1737500263547 / 2174577272561324125)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace25_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace25) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace25, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace25_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
