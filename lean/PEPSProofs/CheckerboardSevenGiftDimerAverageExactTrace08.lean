import PEPSProofs.CheckerboardSevenGiftDimerAverageCharacterCache

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Exact products of the two normalized Wishart trace expectations
at nontrivial cycle multisets of total degree 9. -/
def singleGiftDimerTraceValues08 : List (List ℕ × ℚ) :=
  [([9], 2480085925 / 37842067941870028),
   ([7, 2], 58620360232 / 197242854130973495),
   ([6, 3], 10196659978197 / 41815485075766380940),
   ([5, 4], 1869307191561 / 8363097015153276188),
   ([5, 2, 2], 4763665423353 / 3216575775058952380),
   ([4, 3, 2], 1454185741424 / 1125801521270633333),
   ([3, 3, 3], 20443841971859 / 17218140913550862740),
   ([3, 2, 2, 2], 344286506487 / 39448570826194699)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerTraceValues08_correct (r : List ℕ × ℚ) (hr : r ∈ singleGiftDimerTraceValues08) :
    dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1 = r.2 := by
  simp only [singleGiftDimerTraceValues08, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

#print axioms singleGiftDimerTraceValues08_correct

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
