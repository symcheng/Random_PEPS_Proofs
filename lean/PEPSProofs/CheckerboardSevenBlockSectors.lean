import PEPSProofs.CheckerboardSevenBlockKernel
import PEPSProofs.CheckerboardSevenBondTransform

/-! Match the unrolled sixteen-term expression to the original signed sectors. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

set_option maxRecDepth 4096

private theorem sectorDist_eq (a b : ℕ) :
    sectorDist a b = ((a : ℤ) - b).natAbs := by
  unfold sectorDist
  omega

set_option maxHeartbeats 4000000 in
private theorem sectorTerms_explicit :
    ((List.finRange 16).map fun i ↦ sectorTerms[i.val]) = [
      [(0, 1)], [(0, -1), (1, 1)], [(0, -1), (2, 1)],
      [(0, 1), (1, -1), (2, -1), (3, 1)], [(0, -1), (4, 1)],
      [(0, 1), (1, -1), (4, -1), (5, 1)],
      [(0, 1), (2, -1), (4, -1), (6, 1)],
      [(0, -1), (1, 1), (2, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, 1)],
      [(0, -1), (8, 1)], [(0, 1), (1, -1), (8, -1), (9, 1)],
      [(0, 1), (2, -1), (8, -1), (10, 1)],
      [(0, -1), (1, 1), (2, 1), (3, -1), (8, 1), (9, -1), (10, -1), (11, 1)],
      [(0, 1), (4, -1), (8, -1), (12, 1)],
      [(0, -1), (1, 1), (4, 1), (5, -1), (8, 1), (9, -1), (12, -1), (13, 1)],
      [(0, -1), (2, 1), (4, 1), (6, -1), (8, 1), (10, -1), (12, -1), (14, 1)],
      [(0, 1), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, -1),
       (8, -1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1), (14, -1), (15, 1)]] := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem fastSectorTotal_eq (v : ℕ → ℕ) :
    fastSectorTotal v = ((List.finRange 16).map fun i ↦
      (sectorAt (Vector.ofFn fun j ↦ v j.val) i).natAbs).sum := by
  let evalRow := fun (row : List (Fin 16 × ℤ)) ↦
    ((row.map fun t ↦ t.2 * Int.ofNat (v t.1.val)).sum).natAbs
  have hs (i : Fin 16) :
      (sectorAt (Vector.ofFn fun j ↦ v j.val) i).natAbs = evalRow sectorTerms[i.val] := by
    simp only [sectorAt, Vector.getElem_ofFn, evalRow]
  simp only [hs]
  change _ = ((List.finRange 16).map (evalRow ∘ fun i : Fin 16 ↦ sectorTerms[i.val])).sum
  rw [← List.map_map, sectorTerms_explicit]
  simp only [evalRow, fastSectorTotal, sectorDist_eq, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, neg_mul, one_mul, add_zero, Int.ofNat_eq_natCast, Int.natAbs_natCast,
    Nat.cast_add, Fin.coe_ofNat_eq_mod, Nat.reduceMod, add_assoc,
    Int.sub_eq_add_neg, Int.neg_add, Int.add_comm, Int.add_left_comm]

#print axioms fastSectorTotal_eq

end PEPSProofs.ReadoutBorn.CheckerboardSeven
