import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues42 : List (List ℕ × ℚ) :=
  [([7, 3, 2, 2, 2], 152047925339609260282349 / 3756869077178593622414252078041580),
   ([6, 6, 4], 27817152048670155631178473 / 23451315997018076039515365034155052755),
   ([6, 6, 2, 2], 16686794831272634938364403 / 2299148627158634905834839709230887525),
   ([6, 5, 5], 153822366705084984767 / 134134948183734982745124239651412)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues42_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues42) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues42, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues42_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
