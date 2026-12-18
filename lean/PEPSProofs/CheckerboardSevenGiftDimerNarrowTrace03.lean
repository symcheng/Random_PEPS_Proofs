import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace03 : List (List ℕ × ℚ) :=
  [([4], 2072 / 472175),
   ([2, 2], 7781 / 472175)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace03_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace03) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace03, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace03_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
