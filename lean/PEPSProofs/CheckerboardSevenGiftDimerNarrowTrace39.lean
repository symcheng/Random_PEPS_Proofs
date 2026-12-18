import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace39 : List (List ℕ × ℚ) :=
  [([8, 6, 2], 12153044227701 / 10136576824068449924750),
   ([8, 5, 3], 243865934179 / 254662767501227067075),
   ([8, 4, 4], 699110588153393 / 775448127041236419243375),
   ([8, 4, 2, 2], 12048714808 / 4753996426087339725)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace39_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace39) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace39, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace39_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
