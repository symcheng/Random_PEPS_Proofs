import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace32 : List (List ℕ × ℚ) :=
  [([5, 4, 3, 3], 7375434238 / 1304746363536794475),
   ([5, 4, 2, 2, 2], 11997758468537 / 624712558861417194630),
   ([5, 3, 3, 2, 2], 18021474 / 1068588340324975),
   ([5, 2, 2, 2, 2, 2], 196097200383 / 3305357454293212670),
   ([4, 4, 4, 3], 131936023211 / 24790180907199095025)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace32_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace32) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace32, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace32_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
