import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace30 : List (List ℕ × ℚ) :=
  [([7, 2, 2, 2, 2], 6260993697798529947194499595337 / 60900166600615798252548484133393020534935),
   ([6, 6, 3], 43371341575760790337958649552 / 24500067023236240676312608559410985272675),
   ([6, 5, 4], 56382977394319234861712753504 / 32792397400331583674449183764134703364965),
   ([6, 5, 2, 2], 217272760739322586156825506064 / 16609136345622490432513222945470823782255),
   ([6, 4, 3, 2], 227998874955868968759246903519 / 18454595939580544925014692161634248646950)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace30_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace30) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace30, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace30_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
