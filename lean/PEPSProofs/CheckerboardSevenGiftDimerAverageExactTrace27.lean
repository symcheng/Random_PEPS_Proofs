import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues27 : List (List ℕ × ℚ) :=
  [([10, 5], 2371423503511162080637 / 922871405264128133779934675946876),
   ([10, 3, 2], 6250526110592887479451 / 452387943756925555774477782326900),
   ([9, 6], 18435135705103009987623 / 7690595043867734448166122299557300),
   ([9, 4, 2], 91140357980205172088923 / 7690595043867734448166122299557300),
   ([9, 3, 3], 84082938278368811848231 / 7690595043867734448166122299557300)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues27_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues27) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues27, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues27_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
