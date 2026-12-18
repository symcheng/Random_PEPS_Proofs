import PEPSProofs.ReadoutWickEightLengthLookup
import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Evaluate the two integer rows together, sharing the distance computation. -/

namespace PEPSProofs.ReadoutBorn

def wickEightPackedEdgePair (inverse target : ℕ) : ℕ × ℕ :=
  let edge := 6 ^ (7 - wickEightPackedDistanceLookupFromInverse inverse target)
  (edge, edge ^ 2)

/-- Accumulate the bond weight and its square using one Cayley distance. -/
def wickEightPackedEdgeSums (inverse : ℕ) (targets : List ℕ) : ℕ × ℕ :=
  targets.foldl (fun sums target ↦ (sums.1 + (wickEightPackedEdgePair inverse target).1,
    sums.2 + (wickEightPackedEdgePair inverse target).2)) (0, 0)

/-- The integer contributions from one orbit to the two rows. -/
def wickEightSixPackedRowTerm (inverse : ℕ) (j : Fin wickEightSixData.size) : ℕ × ℕ :=
  let code := wickEightPermCode (wickEightSixRepresentative j)
  let a := wickEightSixNumerator j
  let site := 2 ^ (7 - wickEightPackedLength code)
  let targets := wickEightSixCachedOrbit j
  let edges := wickEightPackedEdgeSums inverse targets
  (site * a ^ 3 * edges.1, site * a ^ 2 * edges.2)

/-- Sum the contributions for a supplied list of target orbit indices. -/
def wickEightSixPackedRows (i : Fin wickEightSixData.size) (targets : List (Fin wickEightSixData.size)) : ℕ × ℕ :=
  let inverse := wickEightPackedInverse (wickEightPermCode (wickEightSixRepresentative i))
  targets.foldl (fun sums j ↦ (sums.1 + (wickEightSixPackedRowTerm inverse j).1,
    sums.2 + (wickEightSixPackedRowTerm inverse j).2)) (0, 0)

/-- Compare the two row numerators against the permitted costs. -/
def wickEightSixRowInequalities (a : ℕ) (sums : ℕ × ℕ) : Bool :=
  decide (200 * sums.1 ≤ 267 * wickEightSixRowScale 1 * a) &&
    decide (500 * sums.2 ≤ 521 * wickEightSixRowScale 2 * a ^ 2)

/-- Check the integer inequalities for one representative. -/
def wickEightSixPackedRowCheck (i : Fin wickEightSixData.size) : Bool :=
  wickEightSixRowInequalities (wickEightSixNumerator i)
    (wickEightSixPackedRows i (List.finRange wickEightSixData.size))

end PEPSProofs.ReadoutBorn
