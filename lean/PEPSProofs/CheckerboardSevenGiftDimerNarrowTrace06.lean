import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace06 : List (List ℕ × ℚ) :=
  [([7], 4719 / 84004225),
   ([5, 2], 841911 / 6283516030),
   ([4, 3], 1727327 / 15708790075),
   ([3, 2, 2], 244650 / 628351603)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace06_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace06) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace06, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace06_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
