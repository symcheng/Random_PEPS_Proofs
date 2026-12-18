import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace02 : List (List ℕ × ℚ) :=
  [([3], 6 / 275)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace02_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace02) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace02, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace02_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
