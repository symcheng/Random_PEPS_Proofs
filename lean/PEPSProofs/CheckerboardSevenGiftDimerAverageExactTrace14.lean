import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 12. -/
def singleGiftDimerTraceValues14 : List (List ℕ × ℚ) :=
  [([6, 4, 2], 44257295255855654889 / 13510784151385906739174416700),
   ([6, 3, 3], 156792418339640529 / 51964554428407333612209295),
   ([6, 2, 2, 2], 37584101909118213747 / 1784443189805685795740017300),
   ([5, 5, 2], 1371448519622055 / 433385217366027481609444),
   ([5, 4, 3], 1873198193477356416 / 675539207569295336958720835),
   ([5, 3, 2, 2], 2404912611074819739 / 135107841513859067391744167),
   ([4, 4, 4], 36073077490959496 / 13674882744317719371634025),
   ([4, 4, 2, 2], 400135666667094009401 / 23643872264925336793555229225)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues14_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues14) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues14, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues14_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
