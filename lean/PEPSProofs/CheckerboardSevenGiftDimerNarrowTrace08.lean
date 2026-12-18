import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace08 : List (List ℕ × ℚ) :=
  [([9], 16731 / 4452223925),
   ([7, 2], 122122 / 15137561345),
   ([6, 3], 189917 / 30275122690),
   ([5, 4], 28415179 / 4995395243850),
   ([5, 2, 2], 31411939 / 1665131747950),
   ([4, 3, 2], 1643226 / 105962929415),
   ([3, 3, 3], 158542393 / 11655922235650),
   ([3, 2, 2, 2], 49469 / 924046475)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace08_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace08) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace08, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace08_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
