import PEPSProofs.ReadoutWickEightSixRowProof

/-! Break each integer row into bounded sums for separate kernel checks. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private def wickEightSixBlockTargets (j : Fin 19) : List WickEightSixOrbitIndex :=
  ((List.finRange wickEightSixData.size).drop (8 * j.val)).take 8

private theorem wickEightSixBlockTargets_cover :
    ((List.finRange 19).map wickEightSixBlockTargets).flatten =
      List.finRange wickEightSixData.size := by decide +kernel

/-- Both row numerators contributed by eight consecutive target orbits,
or by the remaining target orbits in the final block. -/
def wickEightSixPackedRowBlock (i : WickEightSixOrbitIndex) (j : Fin 19) : ℕ × ℕ :=
  wickEightSixPackedRows i (wickEightSixBlockTargets j)

private theorem packedRows_flatten (i : WickEightSixOrbitIndex) (blocks : List (List WickEightSixOrbitIndex)) :
    wickEightSixPackedRows i blocks.flatten = (blocks.map (wickEightSixPackedRows i)).sum := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatten_cons, wickEightSixPackedRows_append, ih, List.map_cons, List.sum_cons]

/-- The block partition preserves both full row numerators. -/
theorem wickEightSixPackedRows_eq_blocks (i : WickEightSixOrbitIndex) :
    wickEightSixPackedRows i (List.finRange wickEightSixData.size) =
      ∑ j : Fin 19, wickEightSixPackedRowBlock i j := by
  rw [← wickEightSixBlockTargets_cover, packedRows_flatten]
  simp only [← List.ofFn_id, List.map_ofFn, Function.comp_id, List.sum_ofFn]
  rfl

end PEPSProofs.ReadoutBorn
