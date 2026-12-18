import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues46 : List (List ℕ × ℚ) :=
  [([5, 3, 2, 2, 2, 2], 5718311928487140580581 / 29579211707183594031408162690605),
   ([4, 4, 4, 4], 8614473257023079251319071 / 1803947384386005849193489618011927135),
   ([4, 4, 4, 2, 2], 9678370752965153735129424 / 328449803879804986547834244175841075),
   ([4, 4, 3, 3, 2], 3535306782248387230653 / 129809229870489076789975000168300)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues46_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues46) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues46, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues46_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
