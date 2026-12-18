import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace28 : List (List ℕ × ℚ) :=
  [([9, 2, 2, 2], 134915833 / 10244723079262375),
   ([8, 7], 11594297 / 5440977329177625),
   ([8, 5, 2], 2350549087 / 551379134034790110),
   ([8, 4, 3], 3044799626947 / 867656331751968325875),
   ([8, 3, 2, 2], 419248128936 / 41316968178665158375)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace28_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace28) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace28, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace28_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
