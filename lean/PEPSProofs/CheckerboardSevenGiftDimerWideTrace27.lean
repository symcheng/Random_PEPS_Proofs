import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace27 : List (List ℕ × ℚ) :=
  [([10, 5], 891649496326175271603740981 / 2981127036393780334040834887648609396815),
   ([10, 3, 2], 14942027777624304492470403 / 6968506396432399097804663131483425425),
   ([9, 6], 18726105683679711585697972323 / 64591085788531907237551422565719870264325),
   ([9, 4, 2], 10022402293743795788840416783 / 4968545060656300556734724812747682328025),
   ([9, 3, 3], 5014764324926050321472786809 / 2583643431541276289502056902628794810573)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace27_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace27) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace27, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace27_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
