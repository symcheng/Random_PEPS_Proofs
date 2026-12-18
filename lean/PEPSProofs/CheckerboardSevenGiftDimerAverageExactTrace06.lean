import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 7. -/
def singleGiftDimerTraceValues06 : List (List ℕ × ℚ) :=
  [([7], 1053700637 / 354428590233653),
   ([5, 2], 361270671363 / 24101144135888404),
   ([4, 3], 23123548329 / 1772142951168265),
   ([3, 2, 2], 540511837600 / 6025286033972101)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues06_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues06) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues06, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues06_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
