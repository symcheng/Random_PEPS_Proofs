import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues44 : List (List ℕ × ℚ) :=
  [([6, 3, 3, 2, 2], 1292796402842235947894349 / 38507908041080584629746083799926195),
   ([6, 2, 2, 2, 2, 2], 22027371697524749066219109 / 96806257985626732877256408809721580),
   ([5, 5, 4, 2], 149564780773309817604291 / 26298083540250155356899764546291060),
   ([5, 5, 3, 3], 59661833263258498603809 / 11349699212107961785609372067346668)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues44_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues44) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues44, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues44_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
