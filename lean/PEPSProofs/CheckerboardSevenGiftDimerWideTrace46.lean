import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace46 : List (List ℕ × ℚ) :=
  [([5, 3, 2, 2, 2, 2], 54029865131743512284994944916589021 / 684497572535388033759227445497959753139157755),
   ([4, 4, 4, 4], 1224108511048606907622794464299425 / 916173674008903983646965965512653823432411149),
   ([4, 4, 4, 2, 2], 24755547220114024369976426787176 / 2445899307958088294316961472614016220340025),
   ([4, 4, 3, 3, 2], 152822683057721292790903985048669 / 15687492113110497335963959789869207482180850)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace46_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace46) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace46, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace46_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
