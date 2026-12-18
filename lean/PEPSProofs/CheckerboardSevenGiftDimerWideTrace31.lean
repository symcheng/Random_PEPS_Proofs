import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace31 : List (List ℕ × ℚ) :=
  [([6, 3, 3, 3], 109667939744000760636670350336 / 9227297969790272462507346080817124323475),
   ([6, 3, 2, 2, 2], 5389657124206141086716073882489 / 56840155493908078369045251857833485832606),
   ([5, 5, 5], 1665790959476070218623254624 / 980002680929449627052504342376439410907),
   ([5, 5, 3, 2], 22533753028417047660615868584 / 1845459593958054492501469216163424864695),
   ([5, 4, 4, 2], 398342533391353123724481358963 / 33218272691244980865026445890941647564510)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace31_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace31) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace31, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace31_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
