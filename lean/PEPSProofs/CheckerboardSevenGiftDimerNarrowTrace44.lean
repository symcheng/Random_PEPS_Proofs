import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace44 : List (List ℕ × ℚ) :=
  [([6, 3, 3, 2, 2], 21038590592368 / 4668817404189162896375),
   ([6, 2, 2, 2, 2, 2], 15473789333153 / 1003816345684448439150),
   ([5, 5, 4, 2], 483380676559 / 281469374606619389925),
   ([5, 5, 3, 3], 9844133470761 / 6536344365864828054925)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace44_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace44) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace44, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace44_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
