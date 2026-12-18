import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 13. -/
def singleGiftDimerTraceValues17 : List (List ℕ × ℚ) :=
  [([7, 4, 2], 576390321053838003231 / 1178815917208420362992967857075),
   ([7, 3, 3], 424975329179306511889 / 943052733766736290394374285660),
   ([7, 2, 2, 2], 3657045815090857463568 / 1178815917208420362992967857075),
   ([6, 5, 2], 152082504929383985280 / 330068456818357701638030999981),
   ([6, 4, 3], 1420750704001607583 / 3515480421965680068569932900),
   ([6, 3, 2, 2], 12070903781929285130997 / 4715263668833681451971871428300),
   ([5, 5, 3], 28332979465777814421 / 72542517982056637722644175820),
   ([5, 4, 4], 2453894116177121877783 / 6601369136367154032760619999620)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues17_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues17) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues17, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues17_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
