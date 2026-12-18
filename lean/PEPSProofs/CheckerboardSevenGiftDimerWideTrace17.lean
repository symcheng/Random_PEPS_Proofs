import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace17 : List (List ℕ × ℚ) :=
  [([7, 4, 2], 127382874117374319995032613777 / 948600725866289692407297260644751098675),
   ([7, 3, 3], 9022542326577973996252361 / 69968705577450834770960520792531890),
   ([7, 2, 2, 2], 90200282189395825499158229382 / 86236429624208153855208841876795554425),
   ([6, 5, 2], 174487276798051049064126969248 / 1328041016212805569370216164902651538145),
   ([6, 4, 3], 328827963601776882934598977087 / 2656082032425611138740432329805303076290),
   ([6, 3, 2, 2], 4483204612884451005537271137 / 4661428628335575884065342804151111050),
   ([5, 5, 3], 279568011576346593596500168 / 2285784881605517331101921109987352045),
   ([5, 4, 4], 186964770413186282401272309 / 1557819373856663424481191982290500338)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace17_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace17) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace17, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace17_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
