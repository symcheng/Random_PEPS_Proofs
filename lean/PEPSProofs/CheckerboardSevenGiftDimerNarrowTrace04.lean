import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace04 : List (List ℕ × ℚ) :=
  [([5], 623 / 642158),
   ([3, 2], 2107 / 729725)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace04_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace04) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace04, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace04_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
