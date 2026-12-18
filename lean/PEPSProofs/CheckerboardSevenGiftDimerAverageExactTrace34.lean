import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues34 : List (List ℕ × ℚ) :=
  [([3, 2, 2, 2, 2, 2, 2], 59190404116241345608224 / 6699124602672242550667353919475)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues34_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues34) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues34, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues34_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
