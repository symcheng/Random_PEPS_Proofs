import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace10 : List (List ℕ × ℚ) :=
  [([4, 3, 3], 91224898141536243 / 1140775440270497222007830),
   ([4, 2, 2, 2], 2973702869690756249072 / 4398066655657625493767464163),
   ([3, 3, 2, 2], 16074069117127127141359 / 24858637618934404964772623530),
   ([2, 2, 2, 2, 2], 1103004697917019779 / 197639269116866287411471)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace10_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace10) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace10, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace10_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
