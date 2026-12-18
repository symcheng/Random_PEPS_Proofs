import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace45 : List (List ℕ × ℚ) :=
  [([5, 5, 2, 2, 2], 40015407821 / 8041982131617696855),
   ([5, 4, 4, 3], 399284073841 / 281469374606619389925),
   ([5, 4, 3, 2, 2], 349067674312 / 84887589167075689025),
   ([5, 3, 3, 3, 2], 355037773503 / 98290892719771850450)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace45_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace45) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace45, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace45_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
