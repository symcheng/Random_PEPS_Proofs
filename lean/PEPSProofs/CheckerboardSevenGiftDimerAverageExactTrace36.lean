import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues36 : List (List ℕ × ℚ) :=
  [([12, 2, 2], 78013446509491221710848 / 27048807378336881245115761285069265),
   ([11, 5], 308305463427140355800 / 731824496708318802918251366333439),
   ([11, 3, 2], 35579647635693778696509 / 15856197428680240729895446270557845),
   ([10, 6], 1923203549378520274880059 / 4937119157266963376740076849295800580)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues36_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues36) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues36, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues36_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
