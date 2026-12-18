import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 14. -/
def singleGiftDimerTraceValues20 : List (List ℕ × ℚ) :=
  [([9, 5], 1227734619505554040000 / 76905950438677344481661222995573),
   ([9, 3, 2], 4762744788602981243301 / 54932821741912388915472302139695),
   ([8, 6], 1517312609416280725277 / 100750153413114425085145706981100),
   ([8, 4, 2], 38360277414541971632 / 510211966643149123053922310895),
   ([8, 3, 3], 5859144167984902159049 / 84512033449095982946880464830300)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues20_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues20) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues20, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues20_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
