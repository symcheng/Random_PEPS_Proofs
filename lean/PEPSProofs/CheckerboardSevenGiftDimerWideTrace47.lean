import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace47 : List (List ℕ × ℚ) :=
  [([4, 4, 2, 2, 2, 2], 253500314254328995143752038837932233 / 3272048835746085655882021305402335083687182675),
   ([4, 3, 3, 3, 3], 433752380265701979029898085332 / 46251711051487765298540984465448582587075),
   ([4, 3, 3, 2, 2, 2], 3166833331213653003905806851361549 / 42515377176111057997467543198631040567649550),
   ([4, 2, 2, 2, 2, 2, 2], 535802555710960494454929509366391494 / 892376955203477906149642174200636841005595275)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace47_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace47) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace47, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace47_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
