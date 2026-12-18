import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 15. -/
def singleGiftDimerTraceValues31 : List (List ℕ × ℚ) :=
  [([6, 3, 3, 3], 572224242695015291904 / 14456005721555891819861132142025),
   ([6, 3, 2, 2, 2], 82474043177010277849419 / 307623801754709377926644891982292),
   ([5, 5, 5], 80897436478844801091 / 10607717301886530273332582482148),
   ([5, 5, 3, 2], 211772904435721025331 / 5110029929480222224695097873460),
   ([5, 4, 4, 2], 26020322828500236650683 / 659193860902948666985667625676340)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues31_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues31) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues31, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues31_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
