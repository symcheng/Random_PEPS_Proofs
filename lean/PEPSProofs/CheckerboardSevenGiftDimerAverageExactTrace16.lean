import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 13. -/
def singleGiftDimerTraceValues16 : List (List ℕ × ℚ) :=
  [([13], 3630429248929305 / 87854260531902502432268033),
   ([11, 2], 461000419144733420 / 2773684511078636148218747899),
   ([10, 3], 9414969010192660277 / 72542517982056637722644175820),
   ([9, 4], 104834300632863972489 / 943052733766736290394374285660),
   ([9, 2, 2], 131476136387503975205 / 188610546753347258078874857132),
   ([8, 5], 432250830527588469 / 4267206940120978689567304460),
   ([8, 3, 2], 50417734729954402727 / 90678147477570797153305219775),
   ([7, 6], 457118426432519312013 / 4715263668833681451971871428300)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues16_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues16) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues16, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues16_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
