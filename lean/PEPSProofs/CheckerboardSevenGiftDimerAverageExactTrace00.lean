import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 0. -/
def singleGiftDimerTraceValues00 : List (List ℕ × ℚ) :=
  [([], 1 / 1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues00_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues00) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues00, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues00_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
