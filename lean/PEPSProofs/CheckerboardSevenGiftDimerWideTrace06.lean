import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace06 : List (List ℕ × ℚ) :=
  [([7], 4927727752957 / 4103243100340615435),
   ([5, 2], 1209817921430979 / 139510265411580924790),
   ([4, 3], 564331569635631 / 69755132705790462395),
   ([3, 2, 2], 10396630902374150 / 153461291952739017269)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace06_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace06) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace06, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace06_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
