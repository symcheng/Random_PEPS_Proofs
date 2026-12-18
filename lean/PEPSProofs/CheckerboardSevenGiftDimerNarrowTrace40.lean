import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace40 : List (List ℕ × ℚ) :=
  [([8, 3, 3, 2], 332618638079 / 149801627941898274750),
   ([8, 2, 2, 2, 2], 848155295871 / 115034583450710045875),
   ([7, 7, 2], 154225162 / 129863726415720075),
   ([7, 6, 3], 51658029479 / 55361471195918927625)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace40_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace40) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace40, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace40_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
