import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues45 : List (List ℕ × ℚ) :=
  [([5, 5, 2, 2, 2], 46530793805125090397123 / 1324054144678988583257745001716660),
   ([5, 4, 4, 3], 58715755914308061321959 / 11719798099459308365574895069542755),
   ([5, 4, 3, 2, 2], 91607120049801795763632 / 2962146772390814202288160292302015),
   ([5, 3, 3, 3, 2], 437966544480811086447 / 15325005687426359418862236115780)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues45_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues45) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues45, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues45_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
