import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 4. -/
def singleGiftDimerTraceValues03 : List (List ℕ × ℚ) :=
  [([4], 137424 / 115337911),
   ([2, 2], 4913903 / 576689555)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues03_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues03) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues03, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues03_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
