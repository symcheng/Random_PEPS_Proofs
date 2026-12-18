import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace38 : List (List ℕ × ℚ) :=
  [([9, 5, 2], 886232494989501147871036956654 / 3660414826392449378391590617636148412508865),
   ([9, 4, 3], 71320253366990975038421031431316 / 311135260243358197163285202499072615063253525),
   ([9, 3, 2, 2], 59741963185916021381080616000 / 34474821079596476139976199722888932416981),
   ([8, 8], 45694168992377793128767378096773 / 1288988935293912531105038696067586548119193175)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace38_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace38) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace38, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace38_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
