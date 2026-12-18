import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace00 : List (List ℕ × ℚ) :=
  [([], 1 / 1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace00_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace00) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace00, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace00_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
