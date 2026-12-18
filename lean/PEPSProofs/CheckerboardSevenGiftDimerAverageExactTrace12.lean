import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 11. -/
def singleGiftDimerTraceValues12 : List (List ℕ × ℚ) :=
  [([5, 3, 3], 1236378336032005 / 58995377119144998549199),
   ([5, 2, 2, 2], 575842611607400061 / 3876839067829528476090220),
   ([4, 4, 3], 3862195704232584 / 193841953391476423804511),
   ([4, 3, 2, 2], 9678687385984199 / 74554597458260163001735),
   ([3, 3, 3, 2], 4027686103991847 / 33711644068082856313828),
   ([3, 2, 2, 2, 2], 201764191776019416 / 233947185127643959764065)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues12_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues12) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues12_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
