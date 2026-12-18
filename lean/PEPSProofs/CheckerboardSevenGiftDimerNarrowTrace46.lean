import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace46 : List (List ℕ × ℚ) :=
  [([5, 3, 2, 2, 2, 2], 242045540922649 / 19609033097594484164775),
   ([4, 4, 4, 4], 6839250145680719 / 5117957638472160367006275),
   ([4, 4, 4, 2, 2], 30838866045624 / 7964453218910924940875),
   ([4, 4, 3, 3, 2], 1121169678581 / 329563581472176204450)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace46_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace46) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace46, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace46_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
