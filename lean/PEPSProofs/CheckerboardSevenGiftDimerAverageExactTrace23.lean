import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 14. -/
def singleGiftDimerTraceValues23 : List (List ℕ × ℚ) :=
  [([6, 2, 2, 2, 2], 6481389161924479272887 / 2982777651144564104007545817540),
   ([5, 5, 4], 136926451098937474485 / 2585073964325288890139873041868),
   ([5, 5, 2, 2], 11844962999174868245357 / 35770209506361555572865685114220),
   ([5, 4, 3, 2], 111815367989343662090064 / 384529752193386722408306114977865),
   ([5, 3, 3, 3], 9598811538997638901877 / 35770209506361555572865685114220)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues23_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues23) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues23, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues23_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
