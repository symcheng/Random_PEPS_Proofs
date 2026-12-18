import PEPSProofs.ReadoutWickEightGauge
import PEPSProofs.ReadoutWickEightLengthLookup
import PEPSProofs.ReadoutWickEightSixGaugeData

/-! Check the total gauge site weight that multiplies the torus fourth moment. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private def siteNumerator : ℕ :=
  ((List.finRange wickEightSixData.size).map fun i ↦
    let word := wickEightPermCode (wickEightSixRepresentative i)
    2 ^ (7 - wickEightPackedLengthLookup word) * wickEightSixNumerator i ^ 4 * wickEightSixOrbitSize i).sum

private theorem siteNumerator_eq :
    siteNumerator = wickEightSixRowNumerator wickEightSixWeight 0 1 := by
  rw [← wickEightSixOrbitRow_eq, siteNumerator, ← List.ofFn_id, List.map_ofFn, Function.comp_id,
    List.sum_ofFn, wickEightSixOrbitRow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [wickEightPackedLengthLookup_code, Nat.zero_mul, pow_zero, Nat.sub_zero, Finset.sum_const,
    nsmul_eq_mul, wickEightSixOrbitSize_eq, mul_one, Nat.cast_id]

set_option maxRecDepth 16000 in
private theorem siteNumerator_value : siteNumerator = 16488725590537775078153444383392 := by
  decide +kernel

/-- The total site weight is a fixed rational independent of the torus
size and bond dimension. -/
theorem wickEightSixGaugeSiteSum :
    (∑ s ∈ wickEightSpinStates, wickEightGaugeSite (wickEightSixGauge wickEightSixWeight) s) =
      (515272674704305471192295136981 / 10000000000000000000000000000 : ℝ) := by
  have h := wickEightSixRow_cleared wickEightSixWeight 0 1
  rw [← siteNumerator_eq, siteNumerator_value] at h
  simp only [wickEightGaugeRow, Nat.mul_zero, pow_zero, Nat.sub_zero, mul_one,
    Nat.cast_ofNat] at h
  unfold wickEightGaugeSite
  linarith only [h]

theorem wickEightSixGaugeSiteSum_le :
    (∑ s ∈ wickEightSpinStates, wickEightGaugeSite (wickEightSixGauge wickEightSixWeight) s) ≤ 52 := by
  rw [wickEightSixGaugeSiteSum]
  norm_num

end PEPSProofs.ReadoutBorn
