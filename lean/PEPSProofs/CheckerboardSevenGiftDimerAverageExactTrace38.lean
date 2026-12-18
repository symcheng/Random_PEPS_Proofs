import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues38 : List (List ℕ × ℚ) :=
  [([9, 5, 2], 5455184088610038430065 / 3171239485736048145979089254111569),
   ([9, 4, 3], 9940976030386103476884 / 6574520885062538839224941136572765),
   ([9, 3, 2, 2], 5710584575145078600704 / 616831478918910966609205003660145),
   ([8, 8], 31556586382075280014479 / 85902256399333611866356648476758435)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues38_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues38) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues38, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues38_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
