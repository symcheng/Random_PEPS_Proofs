import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace25 : List (List ℕ × ℚ) :=
  [([4, 2, 2, 2, 2, 2], 47673702172001028338641214899778 / 7750930294623828868506170707886384431719),
   ([3, 3, 3, 3, 2], 1331714724091624885377232386804 / 1845459593958054492501469216163424864695),
   ([3, 3, 2, 2, 2, 2], 8381146585700927406866286467049277 / 1421003887347701959226131296445837145815150),
   ([2, 2, 2, 2, 2, 2, 2], 4079452463538848983127617086495677 / 83045681728112452162566114727354118911275)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace25_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace25) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace25, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace25_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
