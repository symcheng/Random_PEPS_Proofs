import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 10. -/
def singleGiftDimerTraceValues09 : List (List ℕ × ℚ) :=
  [([10], 20762905558865 / 2056678550572694151772),
   ([8, 2], 113298887083367 / 2570848188215867689715),
   ([7, 3], 206462333837791 / 5812352425531526950660),
   ([6, 4], 2286608015371371 / 71983749270044295312020),
   ([6, 2, 2], 2130957053852157 / 10283392752863470758860),
   ([5, 5], 829239655665 / 27034197328053613724),
   ([5, 3, 2], 253807738191909 / 1453088106382881737665),
   ([4, 4, 2], 2465632078971 / 14860394151536807455)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues09_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues09) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues09, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues09_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
