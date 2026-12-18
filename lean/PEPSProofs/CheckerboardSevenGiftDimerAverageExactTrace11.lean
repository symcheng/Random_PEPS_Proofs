import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 11. -/
def singleGiftDimerTraceValues11 : List (List ℕ × ℚ) :=
  [([11], 1391965032000 / 877112911273648976491),
   ([9, 2], 13803573741417 / 2056678550572694151772),
   ([8, 3], 397948390613624 / 74554597458260163001735),
   ([7, 4], 4542484261148064 / 969209766957382119022555),
   ([7, 2, 2], 90450174151761 / 3000649433304588603785),
   ([6, 5], 29502979130205 / 6684205289361255993259),
   ([6, 3, 2], 673099382148134163 / 27137873474806699332631540),
   ([5, 4, 2], 47524295921646423 / 2087528728831284564048580)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues11_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues11) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues11_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
