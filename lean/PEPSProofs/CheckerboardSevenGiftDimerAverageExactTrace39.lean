import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues39 : List (List ℕ × ℚ) :=
  [([8, 6, 2], 253772099182677081375731851 / 156342106646787173596769100227700351700),
   ([8, 5, 3], 53112982511193267282851 / 38507908041080584629746083799926195),
   ([8, 4, 4], 30806428070860554444993931 / 23451315997018076039515365034155052755),
   ([8, 4, 2, 2], 2918417127485950770545456 / 363023467446100248289711533036455925)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues39_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues39) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues39, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues39_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
