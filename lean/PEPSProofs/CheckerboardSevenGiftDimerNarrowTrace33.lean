import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace33 : List (List ℕ × ℚ) :=
  [([4, 4, 3, 2, 2], 1116558993992 / 70350513385294729125),
   ([4, 3, 3, 3, 2], 5514520131 / 395377685920240750),
   ([4, 3, 2, 2, 2, 2], 319971798859 / 6523731817683972375),
   ([3, 3, 3, 3, 3], 28373777944 / 2313750218005248869),
   ([3, 3, 3, 2, 2, 2], 187616858431 / 4349154545122648250)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace33_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace33) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace33, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace33_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
