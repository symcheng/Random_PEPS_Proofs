import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def wideSingleGiftTrace44 : List (List ℕ × ℚ) :=
  [([6, 3, 3, 2, 2], 471796497970685636010531954572196 / 44447894320479742451897886071296087866179075),
   ([6, 2, 2, 2, 2, 2], 3362946445451540642677854533065170601 / 39700859207052505958035191838881665682071149790),
   ([5, 5, 4, 2], 35527603776464281017937466208883 / 24740876115736916882863642608359991077318955),
   ([5, 5, 3, 3], 189345204795776559759252566416165 / 136899514507077606751845489099591950627831551)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftTrace44_correct (r : List ℕ × ℚ) (hr : r ∈ wideSingleGiftTrace44) :
    dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [wideSingleGiftTrace44, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms wideSingleGiftTrace44_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
