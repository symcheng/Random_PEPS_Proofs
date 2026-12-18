import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace12 : List (List ℕ × ℚ) :=
  [([5, 3, 3], 9140563965112287598586 / 996831368519269639087382203553),
   ([5, 2, 2, 2], 227270894858181577003491 / 2977548243628987233637635153470),
   ([4, 4, 3], 29425040322174471157564 / 3275303067991885957001398668817),
   ([4, 3, 2, 2], 276086816033854968977 / 3860261335733345592442915065),
   ([3, 3, 3, 2], 169338511064689065 / 2472707846207942627162918),
   ([3, 2, 2, 2, 2], 1795082111234221375748894 / 3098259658911243472839160902935)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace12_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace12) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace12_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
