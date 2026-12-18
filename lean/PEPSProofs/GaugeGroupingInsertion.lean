import PEPSProofs.GaugeGroupingRankOne
import Mathlib.Data.Matrix.Basis

/-! Summing the inserted labels coherently restores exactly the original bond. -/

open scoped BigOperators Matrix Kronecker

namespace PEPSProofs.GaugeGrouping

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The record-indexed conjugated coordinate projectors resolve the identity for every gauge. -/
theorem sum_gaugeCoordinateProjection (G : (Matrix I I ℂ)ˣ) :
    ∑ j, gaugeCoordinateProjection G j = 1 := by
  simp only [gaugeCoordinateProjection, ← Matrix.single_eq_single_vecMulVec_single]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, mul_one, Units.mul_inv]

/-- Selecting one inserted label at a bond really gives an idempotent. -/
theorem gaugeCoordinateProjection_idempotent (G : (Matrix I I ℂ)ˣ) (i : I) :
    IsIdempotentElem (gaugeCoordinateProjection G i) := by
  change gaugeCoordinateProjection G i * gaugeCoordinateProjection G i = _
  simp only [gaugeCoordinateProjection, ← Matrix.single_eq_single_vecMulVec_single]
  calc
    _ = (G : Matrix I I ℂ) *
        (Matrix.single i i 1 * ((↑(G⁻¹) : Matrix I I ℂ) * (G : Matrix I I ℂ)) *
         Matrix.single i i 1) * (↑(G⁻¹) : Matrix I I ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [Matrix.single_mul_single_same]

end PEPSProofs.GaugeGrouping
