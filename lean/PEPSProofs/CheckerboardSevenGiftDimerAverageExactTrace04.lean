import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 5. -/
def singleGiftDimerTraceValues04 : List (List ℕ × ℚ) :=
  [([5], 96103 / 624181636),
   ([3, 2], 12416649 / 13263859765)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues04_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues04) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues04, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues04_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
