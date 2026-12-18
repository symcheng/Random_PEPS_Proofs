import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace32 : List (List ℕ × ℚ) :=
  [([5, 4, 3, 3], 63876484591194248073122634158 / 5536378781874163477504407648490274594085),
   ([5, 4, 2, 2, 2], 16312274653351465936530796015 / 177440651906060598446551254498959893338),
   ([5, 3, 3, 2, 2], 48474733635675616778868866202 / 548650149555097281554490848048585770585),
   ([5, 2, 2, 2, 2, 2], 2827518324434776549544679019 / 3963521380652067875554998913129894710),
   ([4, 4, 4, 3], 12548352761869335039287351003 / 1107275756374832695500881529698054918817)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace32_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace32) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace32, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace32_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
