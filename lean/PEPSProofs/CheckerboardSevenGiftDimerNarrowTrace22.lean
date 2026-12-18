import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace22 : List (List ℕ × ℚ) :=
  [([6, 6, 2], 13526888636 / 913643030977853625),
   ([6, 5, 3], 459316447 / 38886558285802502),
   ([6, 4, 4], 2754511509161 / 247901809071990950250),
   ([6, 4, 2, 2], 514220677826609 / 15617813971535429865750),
   ([6, 3, 3, 2], 91088192044 / 3155113933643521185)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace22_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace22) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace22, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace22_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
