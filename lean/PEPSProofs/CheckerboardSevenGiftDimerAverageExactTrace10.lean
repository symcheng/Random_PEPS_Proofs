import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 10. -/
def singleGiftDimerTraceValues10 : List (List ℕ × ℚ) :=
  [([4, 3, 3], 887171515809831 / 5812352425531526950660),
   ([4, 2, 2, 2], 19802298499342944 / 17995937317511073828005),
   ([3, 3, 2, 2], 41159570965823041 / 40686466978720688654620),
   ([2, 2, 2, 2, 2], 225513989460375 / 30245272802539619879)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues10_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues10) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues10, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues10_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
