import PEPSProofs.CheckerboardCurveLaplace
import PEPSProofs.LowCornerChord

/-! Fixed-input row estimates with the same Gaussian denominator and
the actual inverse-square moment in both square bounds. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I]

structure RowBounds (k : ℕ) [NeZero k] (σ : Matrix I I ℂ) : Prop where
  inverse :
    (∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I)) ≤
      1 + (excess k : ℝ) * ‖σ‖ ^ 2
  matrix (B : Matrix I I ℂ) :
    Integrable (fun g ↦ ‖tracelessPart (deletionRowOutput B g)‖ ^ 2 / cbCurveRead σ g ^ 2)
      (law (Fin k × I)) ∧
    (∫ g, ‖tracelessPart (deletionRowOutput B g)‖ ^ 2 / cbCurveRead σ g ^ 2 ∂law (Fin k × I)) ≤
      (1 - 1 / (k : ℝ) ^ 2) * (∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I)) * ‖B‖ ^ 2
  scalar (E : Matrix I I ℂ) (he : E.IsHermitian) (htr : E.trace = 0) :
    Integrable (fun g ↦ cbCurveRead E g ^ 2 / cbCurveRead σ g ^ 2) (law (Fin k × I)) ∧
    (∫ g, cbCurveRead E g ^ 2 / cbCurveRead σ g ^ 2 ∂law (Fin k × I)) ≤
      (1 + 2 / (k : ℝ)) / k * (∫ g, (cbCurveRead σ g ^ 2)⁻¹ ∂law (Fin k × I)) * ‖E‖ ^ 2

end PEPSProofs.LowCorner
