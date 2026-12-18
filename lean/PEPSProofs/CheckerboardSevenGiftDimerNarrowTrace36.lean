import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace36 : List (List ℕ × ℚ) :=
  [([12, 2, 2], 35093766496 / 17855611999266512625),
   ([11, 5], 6929858187746 / 10381252816373550440175),
   ([11, 3, 2], 11439752082 / 7598633301400637125),
   ([10, 6], 193853693297914 / 301056331674832962765075)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace36_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace36) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace36, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace36_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
