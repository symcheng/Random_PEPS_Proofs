import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues41 : List (List ℕ × ℚ) :=
  [([7, 5, 4], 8262741009261462953596 / 6795513183720103169955191258810505),
   ([7, 5, 2, 2], 859501207039020088609792 / 115523724123241753889238251399778585),
   ([7, 4, 3, 2], 5320978995946000428441 / 813015702873063165158264474738300),
   ([7, 3, 3, 3], 1124109841183194843177679 / 185900245715561443040153507999643700)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues41_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues41) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues41, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues41_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
