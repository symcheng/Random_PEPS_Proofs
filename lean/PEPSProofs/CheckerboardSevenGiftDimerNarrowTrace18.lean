import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace18 : List (List ℕ × ℚ) :=
  [([5, 4, 2, 2], 15291133421 / 121819070797047150),
   ([5, 3, 3, 2], 24592983912 / 223334963127919775),
   ([5, 2, 2, 2, 2], 744503244767 / 1876013690274526110),
   ([4, 4, 3, 2], 115613650631 / 1116674815639598875),
   ([4, 3, 3, 3], 156107 / 1717465831994),
   ([4, 3, 2, 2, 2], 7678671446738 / 23450171128431576375),
   ([3, 3, 3, 2, 2], 52917081353 / 183922910811228050),
   ([3, 2, 2, 2, 2, 2], 1200882085893 / 1116674815639598875)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace18_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace18) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace18, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace18_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
