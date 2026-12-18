import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace14 : List (List ℕ × ℚ) :=
  [([6, 4, 2], 80444946885060462200441379 / 71654698482931577777489689968255550),
   ([6, 3, 3], 7717074881839659918368676 / 7165469848293157777748968996825555),
   ([6, 2, 2, 2], 1951647406867216726228228637 / 220696471327429259554668245102227094),
   ([5, 5, 2], 611050391426064435821451 / 551189988330242905980689922832735),
   ([5, 4, 3], 22416341957278884668562322 / 21496409544879473333246906990476665),
   ([5, 3, 2, 2], 129160314409914514477722177 / 15764033666244947111047731793016221),
   ([4, 4, 4], 4683732911356017125386 / 4580526218810882875185788832405),
   ([4, 4, 2, 2], 962806280700942324102935781 / 119943734417081119323189263642514725)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace14_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace14) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace14, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace14_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
