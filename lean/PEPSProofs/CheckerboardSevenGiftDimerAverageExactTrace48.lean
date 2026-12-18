import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues48 : List (List ℕ × ℚ) :=
  [([3, 3, 3, 3, 2, 2], 211736521314916952223450983 / 1347776781437820462041112932997416825),
   ([3, 3, 2, 2, 2, 2, 2], 12527994768105490009119 / 11631173613556017406855269591460),
   ([2, 2, 2, 2, 2, 2, 2, 2], 42002348567070205873064454723 / 5583646665956684771313182150989298275)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues48_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues48) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues48, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues48_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
