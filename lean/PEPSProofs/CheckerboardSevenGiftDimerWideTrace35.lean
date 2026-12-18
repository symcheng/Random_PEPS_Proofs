import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace35 : List (List ℕ × ℚ) :=
  [([16], 595171348878196112405678 / 74378165327617683202814689000193521665),
   ([14, 2], 34136477369207157712389776 / 702460450316389230248805396112938815725),
   ([13, 3], 155374655254864689963814902 / 3600644133771836886082619139913582935775),
   ([12, 4], 88451423006855307049799324 / 2212443985811610616749561158260153370175)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace35_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace35) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace35, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace35_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
