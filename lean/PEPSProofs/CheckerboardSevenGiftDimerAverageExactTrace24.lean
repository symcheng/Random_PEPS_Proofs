import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 14. -/
def singleGiftDimerTraceValues24 : List (List ℕ × ℚ) :=
  [([5, 3, 2, 2, 2], 20229320038101076329603 / 10986564348382477783094460427939),
   ([4, 4, 4, 2], 93933484167971566893616 / 339290957817694166830858336745175),
   ([4, 4, 3, 3], 589013906484060273 / 2305055787285808833095439100),
   ([4, 4, 2, 2, 2], 288748112063908145823181 / 164798465225737166746416906419085),
   ([4, 3, 3, 2, 2], 982548706944082503611 / 608000240640978294581873847700)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues24_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues24) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues24, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues24_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
