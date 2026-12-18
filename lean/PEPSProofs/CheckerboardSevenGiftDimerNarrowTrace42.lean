import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace42 : List (List ℕ × ℚ) :=
  [([7, 3, 2, 2, 2], 12687608297 / 2214458847836757105),
   ([6, 6, 4], 5966183894036 / 7114203000378315772875),
   ([6, 6, 2, 2], 202594959281464 / 86160903004581824360375),
   ([6, 5, 5], 71989792238 / 88461803447794665405)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace42_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace42) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace42, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace42_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
