import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace43 : List (List ℕ × ℚ) :=
  [([6, 5, 3, 2], 5177583823 / 2753111000013265590),
   ([6, 4, 4, 2], 2589257741794879 / 1462273610992045819144650),
   ([6, 4, 3, 3], 869954621464 / 560258088502699547565),
   ([6, 4, 2, 2, 2], 2502437143953851 / 487424536997348606381550)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace43_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace43) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace43, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace43_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
