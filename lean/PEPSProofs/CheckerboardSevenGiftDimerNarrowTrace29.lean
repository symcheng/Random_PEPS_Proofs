import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace29 : List (List ℕ × ℚ) :=
  [([7, 6, 2], 310125308131 / 74726382638925501750),
   ([7, 5, 3], 26294255 / 7937393543757286),
   ([7, 4, 4], 352816923563 / 113172565011126303375),
   ([7, 4, 2, 2], 3343889289832 / 371852713607986425375),
   ([7, 3, 3, 2], 177617896183 / 22536528097453722750)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace29_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace29) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace29, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace29_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
