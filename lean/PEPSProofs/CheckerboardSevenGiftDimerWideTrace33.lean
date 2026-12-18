import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace33 : List (List ℕ × ℚ) :=
  [([4, 4, 3, 2, 2], 128096722164369770075048467864 / 1477135018032954219569783052438500151575),
   ([4, 3, 3, 3, 2], 1538517754981012974365427146087 / 18454595939580544925014692161634248646950),
   ([4, 3, 2, 2, 2, 2], 17167103972206531724819824079 / 25560382187784688261793202439936632475),
   ([3, 3, 3, 3, 3], 78557040787483706276066648980 / 980002680929449627052504342376439410907),
   ([3, 3, 3, 2, 2, 2], 64335594983834117883023410857 / 99754572646381323918998336008833776470)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace33_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace33) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace33, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace33_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
