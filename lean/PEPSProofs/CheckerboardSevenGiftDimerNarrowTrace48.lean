import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace48 : List (List ℕ × ℚ) :=
  [([3, 3, 3, 3, 2, 2], 293778764048556 / 32681721829324140274625),
   ([3, 3, 2, 2, 2, 2, 2], 296879355415503 / 9337634808378325792750),
   ([2, 2, 2, 2, 2, 2, 2, 2], 126223117202527 / 1083165637771885791959)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace48_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace48) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace48, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace48_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
