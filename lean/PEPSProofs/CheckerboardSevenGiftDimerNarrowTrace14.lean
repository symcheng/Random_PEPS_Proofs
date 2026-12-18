import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace14 : List (List ℕ × ℚ) :=
  [([6, 4, 2], 480868740471 / 2233349631279197750),
   ([6, 3, 3], 42123194912 / 223334963127919775),
   ([6, 2, 2, 2], 31734456600641 / 46900342256863152750),
   ([5, 5, 2], 35129409 / 168554689153147),
   ([5, 4, 3], 3483660074 / 20303178466174525),
   ([5, 3, 2, 2], 47674223 / 88449490347691),
   ([4, 4, 4], 9478131442 / 58772358717873625),
   ([4, 4, 2, 2], 35621919456373 / 70350513385294729125)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace14_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace14) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace14, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace14_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
