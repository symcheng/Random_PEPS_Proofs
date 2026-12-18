import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace21 : List (List ℕ × ℚ) :=
  [([8, 2, 2, 2], 4820589829757 / 101414376438541752375),
   ([7, 7], 27631018012 / 3756088016242287125),
   ([7, 5, 2], 2263494688 / 150243520649691485),
   ([7, 4, 3], 198981692 / 16045424535403945),
   ([7, 3, 2, 2], 82970751136 / 2253652809745372275)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace21_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace21) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace21, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace21_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
