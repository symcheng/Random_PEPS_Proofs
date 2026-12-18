import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace24 : List (List ℕ × ℚ) :=
  [([5, 3, 2, 2, 2], 1144613341 / 14173917042423725),
   ([4, 4, 4, 2], 11367438272936 / 459347469751042054875),
   ([4, 4, 3, 3], 883461181 / 40672979339128950),
   ([4, 4, 2, 2, 2], 5647432027223 / 74370542721597285075),
   ([4, 3, 3, 2, 2], 16537498743893 / 247901809071990950250)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace24_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace24) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace24, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace24_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
