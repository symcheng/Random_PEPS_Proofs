import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace05 : List (List ℕ × ℚ) :=
  [([6], 488850662223 / 46426045062090158),
   ([4, 2], 9169745281502 / 116065112655225395),
   ([3, 3], 106649126407 / 1414644032362858),
   ([2, 2, 2], 78361555916721 / 116065112655225395)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace05_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace05) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace05, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace05_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
