import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def narrowSingleGiftTrace17 : List (List ℕ × ℚ) :=
  [([7, 4, 2], 116047739821 / 2010014668151277975),
   ([7, 3, 3], 410532369 / 8121271386469810),
   ([7, 2, 2, 2], 17905122326 / 101515892330872625),
   ([6, 5, 2], 4519061024 / 82281302205023075),
   ([6, 4, 3], 2120443045009 / 46900342256863152750),
   ([6, 3, 2, 2], 261805303 / 1897493314595750),
   ([5, 5, 3], 29342703578 / 670004889383759325),
   ([5, 4, 4], 386283149471 / 9380068451372630550)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftTrace17_correct (r : List ℕ × ℚ) (hr : r ∈ narrowSingleGiftTrace17) :
    dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [narrowSingleGiftTrace17, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms narrowSingleGiftTrace17_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
