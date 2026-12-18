import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 2. -/
def singleGiftDimerTraceValues01 : List (List ℕ × ℚ) :=
  [([2], 21 / 229)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues01_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues01) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues01, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues01_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
