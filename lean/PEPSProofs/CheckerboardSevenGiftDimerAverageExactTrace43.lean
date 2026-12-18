import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues43 : List (List ℕ × ℚ) :=
  [([6, 5, 3, 2], 50047071277865344029759 / 8106928008648544132578122905247620),
   ([6, 4, 4, 2], 78817792396205766666324619 / 13400751998296043451151637162374315860),
   ([6, 4, 3, 3], 3949455293362323097533 / 726564302661897823202756298111815),
   ([6, 4, 2, 2, 2], 187347816962932028773637699 / 5154135383960016711981398908605506100)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues43_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues43) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues43, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues43_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
