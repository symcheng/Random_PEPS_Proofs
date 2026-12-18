import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace30 : List (List ℕ × ℚ) :=
  [([7, 2, 2, 2, 2], 108966590681 / 4056575057541670095),
   ([6, 6, 3], 195976628 / 60166169596558375),
   ([6, 5, 4], 928587562708 / 312356279430708597315),
   ([6, 5, 2, 2], 636858618508 / 74370542721597285075),
   ([6, 4, 3, 2], 159170714443 / 22536528097453722750)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace30_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace30) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace30, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace30_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
