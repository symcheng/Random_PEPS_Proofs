import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace09 : List (List ℕ × ℚ) :=
  [([10], 341047882261096309 / 171353246324323071185745357),
   ([8, 2], 13149506178759047 / 988196345584331437057355),
   ([7, 3], 21459794135493821204 / 1775616972781028926055187395),
   ([6, 4], 508658726951054517197 / 43980666556576254937674641630),
   ([6, 2, 2], 52761294780643513539 / 571177487747743570619151190),
   ([5, 5], 4053751053365506915 / 355123394556205785211037479),
   ([5, 3, 2], 13776027532943395599 / 161419724798275356914107945),
   ([4, 4, 2], 71567540764107068243 / 856766231621615355928726785)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace09_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace09) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace09, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace09_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
