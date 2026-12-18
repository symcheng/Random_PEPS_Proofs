import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 13. -/
def singleGiftDimerTraceValues18 : List (List ℕ × ℚ) :=
  [([5, 4, 2, 2], 2218792935510997569369 / 943052733766736290394374285660),
   ([5, 3, 3, 2], 511299463925833505244 / 235763183441684072598593571415),
   ([5, 2, 2, 2, 2], 19970071498213847794587 / 1320273827273430806552123999924),
   ([4, 4, 3, 2], 6221445736361415237 / 3014874468563734943716030325),
   ([4, 3, 3, 3], 89039450820139995 / 46790014079222837528869972),
   ([4, 3, 2, 2, 2], 109325491099739119774272 / 8251711420458942540950774999525),
   ([3, 3, 3, 2, 2], 4740819633706236314471 / 388315831551009060750624705860),
   ([3, 2, 2, 2, 2, 2], 38302962486832582119 / 442332426719857547089293755)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues18_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues18) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues18, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues18_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
