import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace26 : List (List ℕ × ℚ) :=
  [([15], 26340802 / 13544079898305825),
   ([13, 2], 1697309182 / 474042796440703875),
   ([12, 3], 432341804 / 158014265480234625),
   ([11, 4], 6443840156 / 2686242513163988625),
   ([11, 2, 2], 58577251616 / 8666933391529095375)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace26_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace26) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace26, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace26_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
