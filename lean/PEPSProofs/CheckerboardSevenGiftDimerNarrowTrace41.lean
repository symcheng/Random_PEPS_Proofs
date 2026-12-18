import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace41 : List (List ℕ × ℚ) :=
  [([7, 5, 4], 9364496388 / 10985452715739206815),
   ([7, 5, 2, 2], 5481680941568 / 2291964907511043603675),
   ([7, 4, 3, 2], 398333143 / 201943876170626625),
   ([7, 3, 3, 3], 5137875621723 / 2971065620847649115875)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace41_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace41) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace41, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace41_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
