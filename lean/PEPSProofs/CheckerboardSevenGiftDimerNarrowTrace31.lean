import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace31 : List (List ℕ × ℚ) :=
  [([6, 3, 3, 3], 13471123968 / 2174577272561324125),
   ([6, 3, 2, 2, 2], 2438320653987 / 115687510900262443450),
   ([5, 5, 5], 6671019002 / 2313750218005248869),
   ([5, 5, 3, 2], 5142593686 / 751217603248457425),
   ([5, 4, 4, 2], 319448196173 / 49580361814398190050)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace31_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace31) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace31, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace31_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
