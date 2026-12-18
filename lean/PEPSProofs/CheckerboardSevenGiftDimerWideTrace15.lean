import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace15 : List (List ℕ × ℚ) :=
  [([4, 3, 3, 2], 11876069822066300902644823 / 1543331967324680136745931783931658),
   ([4, 2, 2, 2, 2], 134861153717820423710994756 / 2107491131850928758161461469654575),
   ([3, 3, 3, 3], 184173119890559071586464 / 24962275633107412970486839467745),
   ([3, 3, 2, 2, 2], 878156049007716758618485491 / 14330939696586315555497937993651110),
   ([2, 2, 2, 2, 2, 2], 1432860233086930756192977065221 / 2758705891592865744433353063777838675)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace15_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace15) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace15, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace15_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
