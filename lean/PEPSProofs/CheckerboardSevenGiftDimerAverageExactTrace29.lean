import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues29 : List (List ℕ × ℚ) :=
  [([7, 6, 2], 14038055099090918862313 / 1357163831270776667323433346980700),
   ([7, 5, 3], 50984751406833718815 / 5804222674617158074087639471364),
   ([7, 4, 4], 374013273131777237419 / 44712761882951944466082106392775),
   ([7, 4, 2, 2], 42621089682324775195504 / 823992326128685833732084532095425),
   ([7, 3, 3, 2], 617002363147418979017 / 12925369821626444450699365209340)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues29_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues29) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues29, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues29_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
