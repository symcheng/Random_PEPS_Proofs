import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues32 : List (List ℕ × ℚ) :=
  [([5, 4, 3, 3], 2002804540018837650441 / 54932821741912388915472302139695),
   ([5, 4, 2, 2, 2], 9899153995096905087487 / 40124843707136005816518898954212),
   ([5, 3, 3, 2, 2], 290908596166204912143 / 1277507482370055556173774468365),
   ([5, 2, 2, 2, 2, 2], 6791080365748584493 / 4342086492790229338245019436),
   ([4, 4, 4, 3], 1908146976716433471371 / 54932821741912388915472302139695)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues32_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues32) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues32, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues32_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
