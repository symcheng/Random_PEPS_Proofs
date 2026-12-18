import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace11 : List (List ℕ × ℚ) :=
  [([11], 242086233719158608 / 995835532986283355731650553),
   ([9, 2], 182466358599215710863 / 114521086293422585909139813595),
   ([8, 3], 15957238568392204372 / 11082685770331217991207078735),
   ([7, 4], 407379427628983164432 / 297754824362898723363763515347),
   ([7, 2, 2], 35361050555140317732399 / 3275303067991885957001398668817),
   ([6, 5], 398321699629368681180 / 297754824362898723363763515347),
   ([6, 3, 2], 2269002455905112627313157 / 229271214759432016990097906817190),
   ([5, 4, 2], 1896087873180186128577 / 198160081900978407078736306670)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace11_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace11) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace11_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
