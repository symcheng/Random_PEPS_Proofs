import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 16. -/
def singleGiftDimerTraceValues40 : List (List ℕ × ℚ) :=
  [([8, 3, 3, 2], 336289436904698576357737 / 45303421224800687799701275058736700),
   ([8, 2, 2, 2, 2], 21380665353511806481147299 / 429511281996668059331783242383792175),
   ([7, 7, 2], 1773004130878478419943 / 1112945319106375278316360803466075),
   ([7, 6, 3], 78232688131908551970449 / 59242935447816284045763205846040300)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues40_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues40) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues40, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues40_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
