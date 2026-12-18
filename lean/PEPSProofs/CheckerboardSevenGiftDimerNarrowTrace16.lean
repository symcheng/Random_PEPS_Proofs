import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace16 : List (List ℕ × ℚ) :=
  [([13], 948466 / 42283721027625),
   ([11, 2], 2822592316 / 65686753861152875),
   ([10, 3], 587100917 / 17914569234859875),
   ([9, 4], 28860513 / 1005107844860125),
   ([9, 2, 2], 18992319333 / 223334963127919775),
   ([8, 5], 3380871 / 125716275332350),
   ([8, 3, 2], 218740983643 / 3350024446918796625),
   ([7, 6], 5311901301 / 203031784661745250)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace16_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace16) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace16, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace16_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
