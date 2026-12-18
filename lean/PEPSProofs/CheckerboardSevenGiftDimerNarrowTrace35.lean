import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace35 : List (List ℕ × ℚ) :=
  [([16], 1133680714 / 1929736948989051675),
   ([14, 2], 931919828 / 877153158631387125),
   ([13, 3], 3961231114 / 4869712363436321625),
   ([12, 4], 3328893899164 / 4660314731808559795125)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace35_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace35) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace35, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace35_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
