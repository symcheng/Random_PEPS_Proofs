import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace43 : List (List ℕ × ℚ) :=
  [([6, 5, 3, 2], 252020301616660654774421107787 / 170506307768187329370837575164518558510190),
   ([6, 4, 4, 2], 24713152371263180018619511366291873 / 17014653945879645410586510788092142435173349910),
   ([6, 4, 3, 3], 136792819877633786145360970100252 / 97785367505055433394175349356851393305593965),
   ([6, 4, 2, 2, 2], 19690684564297125822154119937559431 / 1784753910406955812299284348401273682011190550)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace43_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace43) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace43, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace43_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
