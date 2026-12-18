import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace47 : List (List ℕ × ℚ) :=
  [([4, 4, 2, 2, 2, 2], 42471861654334411 / 3655684027480114547861625),
   ([4, 3, 3, 3, 3], 13962107354296 / 4668817404189162896375),
   ([4, 3, 3, 2, 2, 2], 2488696470437 / 243590473262043281550),
   ([4, 2, 2, 2, 2, 2, 2], 1333947750693142 / 36926101287677924725875)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace47_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace47) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace47, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace47_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
