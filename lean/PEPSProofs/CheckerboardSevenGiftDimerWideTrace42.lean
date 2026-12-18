import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace42 : List (List ℕ × ℚ) :=
  [([7, 3, 2, 2, 2], 102009407872731385237273982703469 / 8889578864095948490379577214259217573235815),
   ([6, 6, 4], 17008457573470648906028428634697464 / 81206302923516489459617437852257952531509170025),
   ([6, 6, 2, 2], 5060125172766679836302188320033404 / 3201682194117137577260902567651747232425092725),
   ([6, 5, 5], 26769484979870041105469836 / 129251786810658464791179565147267680933)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace42_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace42) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace42, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace42_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
