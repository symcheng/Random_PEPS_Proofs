import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues30 : List (List ℕ × ℚ) :=
  [([7, 2, 2, 2, 2], 266958251855034406437257 / 823992326128685833732084532095425),
   ([6, 6, 3], 1267281948705059786571 / 147896058535917970157040813453025),
   ([6, 5, 4], 24138096982541799377 / 3059918452467268348076706485235),
   ([6, 5, 2, 2], 11497988847050116089 / 235763183441684072598593571415),
   ([6, 4, 3, 2], 3622764229384960522489 / 84512033449095982946880464830300)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues30_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues30) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues30, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues30_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
