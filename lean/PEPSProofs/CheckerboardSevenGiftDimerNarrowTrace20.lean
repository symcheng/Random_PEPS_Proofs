import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace20 : List (List ℕ × ℚ) :=
  [([9, 5], 1614390336 / 210340928909568079),
   ([9, 3, 2], 750455413526 / 41316968178665158375),
   ([8, 6], 10547054420617 / 1419801270139584533250),
   ([8, 4, 2], 37177816 / 2325751093648475),
   ([8, 3, 3], 3468235206059 / 247901809071990950250)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace20_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace20) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace20, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace20_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
