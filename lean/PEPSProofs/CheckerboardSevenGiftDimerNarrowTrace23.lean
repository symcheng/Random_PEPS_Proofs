import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace23 : List (List ℕ × ℚ) :=
  [([6, 2, 2, 2, 2], 3269472270209 / 32335018574607515250),
   ([5, 5, 4], 266989610951 / 24790180907199095025),
   ([5, 5, 2, 2], 16602268603163 / 520593799051180995525),
   ([5, 4, 3, 2], 123371437192 / 4690034225686315275),
   ([5, 3, 3, 3], 2670478170379 / 115687510900262443450)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace23_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace23) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace23, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace23_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
