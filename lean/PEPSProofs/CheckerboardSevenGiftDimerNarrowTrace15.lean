import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace15 : List (List ℕ × ℚ) :=
  [([4, 3, 3, 2], 1389489056267 / 3126689483790876850),
   ([4, 2, 2, 2, 2], 108428560084 / 65686753861152875),
   ([3, 3, 3, 3], 26523997308 / 67971510517192975),
   ([3, 3, 2, 2, 2], 647648115039 / 446669926255839550),
   ([2, 2, 2, 2, 2, 2], 26242272789517 / 4690034225686315275)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace15_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace15) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace15, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace15_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
