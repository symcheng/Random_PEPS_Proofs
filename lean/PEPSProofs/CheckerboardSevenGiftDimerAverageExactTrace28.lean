import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues28 : List (List ℕ × ℚ) :=
  [([9, 2, 2, 2], 16133866550965227384633 / 219731286967649555661889208558780),
   ([8, 7], 636927632558929022379 / 274664108709561944577361510698475),
   ([8, 5, 2], 3324015535214049346387 / 307623801754709377926644891982292),
   ([8, 4, 3], 73887598437850851471 / 7784003080837787903002148076475),
   ([8, 3, 2, 2], 16132096899359427719376 / 274664108709561944577361510698475)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues28_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues28) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues28, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues28_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
