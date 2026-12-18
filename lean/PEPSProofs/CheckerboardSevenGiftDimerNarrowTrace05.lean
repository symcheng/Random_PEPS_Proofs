import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace05 : List (List ℕ × ℚ) :=
  [([6], 130389 / 571228730),
   ([4, 2], 847626 / 1428071825),
   ([3, 3], 860227 / 1653556850),
   ([2, 2, 2], 620543 / 285614365)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace05_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace05) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace05, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace05_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
