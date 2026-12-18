import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace34 : List (List ℕ × ℚ) :=
  [([3, 2, 2, 2, 2, 2, 2], 535557416048206675590330624006126 / 101500277667692997087580806888988367558225)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace34_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace34) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace34, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace34_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
