import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace19 : List (List ℕ × ℚ) :=
  [([14], 2396698 / 366056213467725),
   ([12, 2], 17472459808 / 1422128389322111625),
   ([11, 3], 8395087506 / 895414171054662875),
   ([10, 4], 3772497482507 / 459347469751042054875),
   ([10, 2, 2], 518695731281 / 21873689035763907375)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace19_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace19) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace19, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace19_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
