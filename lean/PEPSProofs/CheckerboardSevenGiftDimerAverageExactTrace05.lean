import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 6. -/
def singleGiftDimerTraceValues05 : List (List ℕ × ℚ) :=
  [([6], 2921024799 / 139312971883748),
   ([4, 2], 1531381192 / 13395478065745),
   ([3, 3], 769080029 / 7332261678092),
   ([2, 2, 2], 10755242421 / 13395478065745)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues05_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues05) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues05, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues05_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
