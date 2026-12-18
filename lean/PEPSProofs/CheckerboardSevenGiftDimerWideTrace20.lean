import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace20 : List (List ℕ × ℚ) :=
  [([9, 5], 6181342881726327902213304640 / 2583643431541276289502056902628794810573),
   ([9, 3, 2], 5139413420358215434135295358 / 297654773219041047177656325187649171725),
   ([8, 6], 301523277432522392498317838077 / 129182171577063814475102845131439740528650),
   ([8, 4, 2], 44205552042221445001191032 / 2706393408118378757131044964228584615),
   ([8, 3, 3], 13373253739788450398844006343 / 851750581826794381154524253613888399090)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace20_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace20) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace20, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace20_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
