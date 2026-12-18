import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 12. -/
def singleGiftDimerTraceValues15 : List (List ℕ × ℚ) :=
  [([4, 3, 3, 2], 22680857616382074439 / 1455007523995405341141860260),
   ([4, 2, 2, 2, 2], 373148195321297619624 / 3377696037846476684793604175),
   ([3, 3, 3, 3], 2952807200896984469 / 205598889260220319943958515),
   ([3, 3, 2, 2, 2], 274770705344477739741 / 2702156830277181347834883340),
   ([2, 2, 2, 2, 2, 2], 119964002923670447901 / 163061188033967839955553305)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues15_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues15) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues15, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues15_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
