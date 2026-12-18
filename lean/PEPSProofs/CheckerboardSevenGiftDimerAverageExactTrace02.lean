import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 3. -/
def singleGiftDimerTraceValues02 : List (List ℕ × ℚ) :=
  [([3], 488 / 49235)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues02_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues02) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues02, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues02_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
