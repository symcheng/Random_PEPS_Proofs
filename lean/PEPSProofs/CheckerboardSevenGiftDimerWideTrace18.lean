import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace18 : List (List ℕ × ℚ) :=
  [([5, 4, 2, 2], 19272630482936420855807589097 / 20696743109809956925250122050430933062),
   ([5, 3, 3, 2], 15412840240421106689606025696 / 17247285924841630771041768375359110885),
   ([5, 2, 2, 2, 2], 3890434656083751625386626234669 / 531216406485122227748086465961060615258),
   ([4, 4, 3, 2], 7313492533372774185053202233 / 8345460931374982631149242762270537525),
   ([4, 3, 3, 3], 200124674177301721564368435 / 237893598963332838221265770694608426),
   ([4, 3, 2, 2, 2], 45674158477089099986918699300086 / 6640205081064027846851080824513257690725),
   ([3, 3, 3, 2, 2], 79267248500121826310764568237 / 12018470734957516464888834071517208490),
   ([3, 2, 2, 2, 2, 2], 4730271252370062608702475672039 / 86236429624208153855208841876795554425)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace18_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace18) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace18, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace18_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
