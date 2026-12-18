import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace22 : List (List ℕ × ℚ) :=
  [([6, 6, 2], 35262407124670904244956227736 / 2244477884543579788177462560198759970575),
   ([6, 5, 3], 54088698239257156229761493379 / 3690919187916108985002938432326849729390),
   ([6, 4, 4], 2389943651914186330164897809719 / 166091363456224904325132229454708237822550),
   ([6, 4, 2, 2], 12339941008744856220566855307 / 111652697992276417005274714893206344450),
   ([6, 3, 3, 2], 274319803433336642516900347768 / 2583643431541276289502056902628794810573)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace22_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace22) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace22, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace22_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
