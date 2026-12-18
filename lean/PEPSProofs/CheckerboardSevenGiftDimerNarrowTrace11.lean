import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace11 : List (List ℕ × ℚ) :=
  [([11], 1830608 / 6574153847655),
   ([9, 2], 104288379 / 186267692350225),
   ([8, 3], 239380388 / 558803077050675),
   ([7, 4], 14078064 / 37253538470045),
   ([7, 2, 2], 660071269 / 558803077050675),
   ([6, 5], 2675568 / 7450707694009),
   ([6, 3, 2], 3171108065 / 3442226954632158),
   ([5, 4, 2], 72006372841 / 86055673865803950)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace11_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace11) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace11_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
