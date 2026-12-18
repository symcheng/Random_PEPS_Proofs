import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace29 : List (List ℕ × ℚ) :=
  [([7, 6, 2], 10737882937553699607262495819 / 5616616155524513672830558483975640892550),
   ([7, 5, 3], 101553144883718982753398596195 / 56840155493908078369045251857833485832606),
   ([7, 4, 4], 3741502750896177729750304406657 / 2131505831021552938839196944668755718722725),
   ([7, 4, 2, 2], 1109646978814831336779728828104 / 83045681728112452162566114727354118911275),
   ([7, 3, 3, 2], 30931159453738511552672823127 / 2407121209510505859784525064560988953950)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace29_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace29) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace29, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace29_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
