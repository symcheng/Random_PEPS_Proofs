import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace39 : List (List ℕ × ℚ) :=
  [([8, 6, 2], 14259591220374465036135850019641 / 60353996970283529884516862023231477169460550),
   ([8, 5, 3], 1966294808654115117133017936951 / 8889578864095948490379577214259217573235815),
   ([8, 4, 4], 767684877818700791207997997706393 / 3530708822761586498244236428359041414413442175),
   ([8, 4, 2, 2], 7241514567467067665884479836744 / 4410749167536607976732249082193142823937275)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace39_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace39) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace39, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace39_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
