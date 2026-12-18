import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 12. -/
def singleGiftDimerTraceValues13 : List (List ℕ × ℚ) :=
  [([12], 9134800230640 / 35961629362219608036131),
   ([10, 2], 43471665172204773 / 41571643542725866889767436),
   ([9, 3], 8554833111411860 / 10392910885681466722441859),
   ([8, 4], 8051695649913192 / 11296642267045072524393325),
   ([8, 2, 2], 27338117557121241 / 6042390049814806233977825),
   ([7, 5], 3870132995665860 / 5874253978863437712684529),
   ([7, 3, 2], 1976589312219959185 / 540431366055436269566976668),
   ([6, 6], 523817166289768707 / 815305940169839199777766525)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues13_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues13) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues13, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues13_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
