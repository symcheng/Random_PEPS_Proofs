import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 14. -/
def singleGiftDimerTraceValues22 : List (List ℕ × ℚ) :=
  [([6, 6, 2], 161065067138619373501 / 2374617654549526898363356000275),
   ([6, 5, 3], 12646656621031096985673 / 219731286967649555661889208558780),
   ([6, 4, 4], 180604584420391116794183 / 3295969304514743334928338128381700),
   ([6, 4, 2, 2], 608094439578817831133237 / 1774752702431015641884489761436300),
   ([6, 3, 3, 2], 607612856369332392311931 / 1922648760966933612041530574889325)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues22_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues22) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues22, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues22_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
