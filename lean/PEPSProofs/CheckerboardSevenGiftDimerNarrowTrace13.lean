import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace13 : List (List ℕ × ℚ) :=
  [([12], 4341064 / 55463062646625),
   ([10, 2], 28925533 / 188574412998525),
   ([9, 3], 2376746372 / 20303178466174525),
   ([8, 4], 93894925982 / 913643030977853625),
   ([8, 2, 2], 19034678377 / 60909535398523575),
   ([7, 5], 1963877916 / 20303178466174525),
   ([7, 3, 2], 2938812877 / 12181907079704715),
   ([6, 6], 67521141424 / 710611246316108375)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace13_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace13) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace13, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace13_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
