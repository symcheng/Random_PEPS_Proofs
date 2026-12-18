import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues26 : List (List ℕ × ℚ) :=
  [([15], 3315432105248 / 2903964066382931347243361),
   ([13, 2], 6784647038675946491 / 1535253202794996230003883876675),
   ([12, 3], 22696670890010431924 / 6652763878778316996683496798925),
   ([11, 4], 51376426329668266292 / 17857418832510219306887280881325),
   ([11, 2, 2], 347561905593899008 / 19697588262275423328351717663)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues26_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues26) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues26, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues26_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
