import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 14. -/
def singleGiftDimerTraceValues25 : List (List ℕ × ℚ) :=
  [([4, 2, 2, 2, 2, 2], 12996558307278442338258112 / 1153589256580160167224918344933595),
   ([3, 3, 3, 3, 2], 1904650557261473221203 / 1277507482370055556173774468365),
   ([3, 3, 2, 2, 2, 2], 6142653621569660868682383 / 591584234143671880628163253812100),
   ([2, 2, 2, 2, 2, 2, 2], 12159250532991757683371281 / 164798465225737166746416906419085)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues25_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues25) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues25, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues25_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
