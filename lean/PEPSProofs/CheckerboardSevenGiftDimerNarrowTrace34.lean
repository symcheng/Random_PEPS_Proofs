import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace34 : List (List ℕ × ℚ) :=
  [([3, 2, 2, 2, 2, 2, 2], 6496189345698 / 41316968178665158375)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace34_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace34) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace34, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace34_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
