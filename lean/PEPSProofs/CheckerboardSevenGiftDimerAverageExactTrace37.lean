import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues37 : List (List ℕ × ℚ) :=
  [([10, 4, 2], 178973277395652997667602181 / 93805263988072304158061460136620211020),
   ([10, 3, 3], 85779661566736116521 / 48711155416772368178580995997196),
   ([10, 2, 2, 2], 133786669981431182168086657 / 11439666340008817580251397577636611100),
   ([9, 7], 71751719143810616585216 / 192539540205402923148730418999630975)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues37_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues37) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues37, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues37_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
