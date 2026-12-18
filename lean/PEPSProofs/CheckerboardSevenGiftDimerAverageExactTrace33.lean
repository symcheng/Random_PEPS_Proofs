import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues33 : List (List ℕ × ℚ) :=
  [([4, 4, 3, 2, 2], 48084280113857498192 / 221733221193280315078022209075),
   ([4, 3, 3, 3, 2], 220005132085895528603341 / 1098656434838247778309446042793900),
   ([4, 3, 2, 2, 2, 2], 2937423809049618229 / 2139411827964465268589778325),
   ([3, 3, 3, 3, 3], 709858254534363425 / 3837813785053013847081252707),
   ([3, 3, 3, 2, 2, 2], 1391918687119045689454293 / 1098656434838247778309446042793900)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues33_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues33) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues33, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues33_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
