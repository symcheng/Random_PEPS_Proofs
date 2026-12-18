import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues35 : List (List ℕ × ℚ) :=
  [([16], 171309197203733096 / 885520282582479170371654286535),
   ([14, 2], 11527784519433271733 / 15644191658957132009899225728785),
   ([13, 3], 8129212325473292320 / 14349499935457231429769634633989),
   ([12, 4], 145467803466538856572 / 306212913717021297114518052283803)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues35_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues35) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues35, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues35_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
