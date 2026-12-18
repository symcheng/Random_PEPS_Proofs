import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace38 : List (List ℕ × ℚ) :=
  [([9, 5, 2], 98995702 / 79985613698954075),
   ([9, 4, 3], 3027407204756 / 2971065620847649115875),
   ([9, 3, 2, 2], 17969162432 / 6254874991258208665),
   ([8, 8], 7744156360083 / 12308700429225974908625)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace38_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace38) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace38, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace38_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
