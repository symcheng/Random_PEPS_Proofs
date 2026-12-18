import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 14. -/
def singleGiftDimerTraceValues21 : List (List ℕ × ℚ) :=
  [([8, 2, 2, 2], 388262652626693162242313 / 823992326128685833732084532095425),
   ([7, 7], 312268186477934001331 / 21128008362273995736720116207575),
   ([7, 5, 2], 3820116878096792161329 / 54932821741912388915472302139695),
   ([7, 4, 3], 1635844422581010805989 / 26796498410688970202669415677900),
   ([7, 3, 2, 2], 9760520856880221861279 / 25550149647401111123475489367300)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues21_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues21) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues21, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues21_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
