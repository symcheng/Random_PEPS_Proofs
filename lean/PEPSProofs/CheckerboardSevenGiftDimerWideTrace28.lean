import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace28 : List (List ℕ × ℚ) :=
  [([9, 2, 2, 2], 153750532474635581137069575 / 9975457264638132391899833600883377647),
   ([8, 7], 29600914072383015580875899 / 103677505278542387219183663829405891275),
   ([8, 5, 2], 30155050235831146019646593639 / 15501860589247657737012341415772768863438),
   ([8, 4, 3], 118776977024579213494639050957 / 64591085788531907237551422565719870264325),
   ([8, 3, 2, 2], 25866425544608196556911278824 / 1845459593958054492501469216163424864695)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace28_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace28) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace28, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace28_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
