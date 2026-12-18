import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace10 : List (List ℕ × ℚ) :=
  [([4, 3, 3], 538110909 / 178169097030650),
   ([4, 2, 2, 2], 495078721072 / 43027836932901975),
   ([3, 3, 2, 2], 12594263953 / 1247183679214550),
   ([2, 2, 2, 2, 2], 192876775 / 4821046154947)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace10_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace10) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace10, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace10_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
