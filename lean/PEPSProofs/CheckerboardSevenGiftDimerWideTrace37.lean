import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace37 : List (List ℕ × ℚ) :=
  [([10, 4, 2], 526021699430724175279869459727591 / 2082212895474781781015831739801485962346388975),
   ([10, 3, 3], 17470703870286959813954543148329 / 71800444671544199345373508269016757322289275),
   ([10, 2, 2, 2], 3985785940045801689566080831604633 / 2082212895474781781015831739801485962346388975),
   ([9, 7], 1587136048876847060410686096374 / 44447894320479742451897886071296087866179075)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace37_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace37) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace37, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace37_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
