import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace21 : List (List ℕ × ℚ) :=
  [([8, 2, 2, 2], 697311523687118797444366606639 / 5536378781874163477504407648490274594085),
   ([7, 7], 1643359452480069678579641536 / 709792151522328650962103544678240332575),
   ([7, 5, 2], 87801955926061194348306331052 / 5536378781874163477504407648490274594085),
   ([7, 4, 3], 138116741806059330509435678046 / 9227297969790272462507346080817124323475),
   ([7, 3, 2, 2], 11684970519572927768993697342762 / 101500277667692997087580806888988367558225)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace21_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace21) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace21, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace21_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
