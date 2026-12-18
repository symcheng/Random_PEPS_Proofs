import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace48 : List (List ℕ × ℚ) :=
  [([3, 3, 3, 3, 2, 2], 18857268251764364943981873687758296 / 263268297128995397599702863653061443515060675),
   ([3, 3, 2, 2, 2, 2, 2], 479046214608648255775027609754337 / 830801762999621354241081982641048371330450),
   ([2, 2, 2, 2, 2, 2, 2, 2], 66955235521613683310051085739178546709 / 14178878288233037842155425656743452029311124925)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace48_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace48) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace48, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace48_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
