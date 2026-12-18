import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace27 : List (List ℕ × ℚ) :=
  [([10, 5], 4574346803 / 2041544310004631355),
   ([10, 3, 2], 3790473013 / 732611594499269625),
   ([9, 6], 56878112031 / 26292616113696009875),
   ([9, 4, 2], 82696967 / 18195582085602775),
   ([9, 3, 3], 5502618407 / 1383821900720842625)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace27_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace27) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace27, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace27_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
