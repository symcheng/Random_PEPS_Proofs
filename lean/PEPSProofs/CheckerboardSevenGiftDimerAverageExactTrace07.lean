import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 8. -/
def singleGiftDimerTraceValues07 : List (List ℕ × ℚ) :=
  [([8], 1009150153 / 2317417705373885),
   ([6, 2], 349102805997 / 168708008951218828),
   ([5, 3], 19309521677 / 11099211115211765),
   ([4, 4], 20482071483 / 12405000658177855),
   ([4, 2, 2], 1357666912 / 121969352914415),
   ([3, 3, 2], 94759003899 / 9269670821495540),
   ([2, 2, 2, 2], 2313089580153 / 30126430169860505)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues07_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues07) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues07, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues07_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
