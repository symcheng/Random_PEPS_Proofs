import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues47 : List (List ℕ × ℚ) :=
  [([4, 4, 2, 2, 2, 2], 8180672443964488790418853 / 44432201585862213034322404384530225),
   ([4, 3, 3, 3, 3], 969568329484532312450961 / 38507908041080584629746083799926195),
   ([4, 3, 3, 2, 2, 2], 5694126709404058664958783 / 33485137427026595330213985912979300),
   ([4, 2, 2, 2, 2, 2, 2], 411441411683085210488744 / 352540039942545602734705807702155)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues47_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues47) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues47, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues47_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
