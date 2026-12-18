import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 14. -/
def singleGiftDimerTraceValues19 : List (List ℕ × ℚ) :=
  [([14], 3150102691370423 / 461730286554886084211694399),
   ([12, 2], 21465187792210334720 / 798331665453398039602019615871),
   ([11, 3], 94381401871330625565 / 4523879437569255557744777823269),
   ([10, 4], 16349841726492985415513 / 922871405264128133779934675946876),
   ([10, 2, 2], 72398311486669894157803 / 659193860902948666985667625676340)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues19_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues19) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues19, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues19_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
