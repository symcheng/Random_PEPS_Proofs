import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace37 : List (List ℕ × ℚ) :=
  [([10, 4, 2], 3174399933419 / 2400768195174106561125),
   ([10, 3, 3], 6670309560907 / 5767362675763083577875),
   ([10, 2, 2, 2], 1125080293088947 / 301056331674832962765075),
   ([9, 7], 268480832906 / 424437945835378445125)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace37_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace37) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace37, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace37_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
