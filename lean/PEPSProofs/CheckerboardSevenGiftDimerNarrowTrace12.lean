import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace12 : List (List ℕ × ℚ) :=
  [([5, 3, 3], 457311858 / 623591839607275),
   ([5, 2, 2, 2], 2220132963 / 819577846340990),
   ([4, 4, 3], 282283332 / 409788923170495),
   ([4, 3, 2, 2], 13712691577 / 6146833847557425),
   ([3, 3, 3, 2], 6343937 / 3239438127830),
   ([3, 2, 2, 2, 2], 323147891422 / 43027836932901975)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace12_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace12) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace12_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
