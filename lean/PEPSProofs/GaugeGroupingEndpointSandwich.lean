import PEPSProofs.GaugeGroupingTrackRankOne
import PEPSProofs.GaugeGroupingEndpointEmbeddingNorm

/-! Algebraic bridge from compiled track words to the digit-embedded endpoint response. -/

open Matrix ManyBody
open scoped Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

private abbrev Track (d : ℕ) := Fin 3 → Fin d
private noncomputable abbrev trackReindex (M : Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ) :
    Matrix (Track d) (Track d) ℂ :=
  Matrix.reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d) M

private theorem trackReindex_mul (M N : Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ) :
    trackReindex M * trackReindex N = trackReindex (M*N) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ (threeWireConfigEquiv d) (threeWireConfigEquiv d)
    (threeWireConfigEquiv d) M N

private theorem trackReindex_transpose (M : Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ) :
    (trackReindex M)ᵀ = trackReindex Mᵀ :=
  Matrix.transpose_reindex (threeWireConfigEquiv d) (threeWireConfigEquiv d) M

/-- The coordinate filter and the compiled unitary are exactly the left endpoint matrix. -/
theorem leftEndpointTrackMatrix (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) {k : ℕ}
    (g : Fin k → GateTileInstruction d)
    (h : gateStripProduct k g = trackReindex (separatorUnitaryMatrix U)) :
    gateTileTrackMatrix false (gateTileCoordinateFilter d true) * gateStripProduct k g =
      trackReindex (leftEndpointMatrix U) := by
  rw [h, gateTileTrackMatrix_coordinateTest]
  exact trackReindex_mul _ _

/-- The complementary filter with the conjugated unitary is the transposed right map. -/
theorem rightEndpointTrackMatrix (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d) {k : ℕ}
    (g : Fin k → GateTileInstruction d)
    (h : gateStripProduct k g = trackReindex ((separatorUnitaryMatrix U).map star)) :
    gateTileTrackMatrix false (gateTileCoordinateFilter d false) * gateStripProduct k g =
      (trackReindex (rightEndpointMatrix U))ᵀ := by
  have hP : (trackReindex (testMatrix (coordinateTest d)ᗮ))ᵀ =
      trackReindex (testMatrix (coordinateTest d)ᗮ) := by
    unfold trackReindex
    rw [← gateTileTrackMatrix_coordinateTest_complement, gateTileTrackMatrix_coordinateFilter,
      Matrix.diagonal_transpose]
  rw [h, gateTileTrackMatrix_coordinateTest_complement, rightEndpointMatrix,
    ← trackReindex_mul, Matrix.transpose_mul, hP, trackReindex_transpose]
  rfl

/-- The exact reference sandwich in the physical output registers. -/
theorem endpointDigitSandwich_eq {EL ER : Type*} [Fintype EL] [Fintype ER]
    [DecidableEq EL] [DecidableEq ER] (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d)
    (E : Track d ↪ EL) (F : Track d ↪ ER) (C : Matrix (Track d) (Track d) ℂ) :
    (Matrix.basisInclusion F * (trackReindex (rightEndpointMatrix U))ᵀ) *
        (C * (Matrix.basisInclusion E * trackReindex (leftEndpointMatrix U))ᵀ) =
      Matrix.basisInclusion F *
        trackReindex ((leftEndpointMatrix U *
          Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm Cᵀ *
          rightEndpointMatrix U)ᵀ) * (Matrix.basisInclusion E)ᵀ := by
  let D := Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm Cᵀ
  have hD : trackReindex Dᵀ = C := by
    rw [Matrix.transpose_reindex, Matrix.transpose_transpose]
    ext i j
    simp only [trackReindex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
  change _ = Matrix.basisInclusion F *
    trackReindex ((leftEndpointMatrix U * D * rightEndpointMatrix U)ᵀ) * (Matrix.basisInclusion E)ᵀ
  simp only [Matrix.transpose_mul, ← trackReindex_mul, ← trackReindex_transpose, hD, Matrix.mul_assoc]

/-- The coherent physical endpoint matrix vanishes in the actual digit coordinates. -/
theorem endpointDigitSandwich_coherent_zero {EL ER : Type*} [Fintype EL] [Fintype ER]
    [DecidableEq EL] [DecidableEq ER] (U : ThreeWire d ≃ₗᵢ[ℂ] ThreeWire d)
    (E : Track d ↪ EL) (F : Track d ↪ ER) :
    (Matrix.basisInclusion F * (trackReindex (rightEndpointMatrix U))ᵀ) *
        ((Matrix.basisInclusion E * trackReindex (leftEndpointMatrix U))ᵀ) = 0 := by
  have h := endpointDigitSandwich_eq U E F (1 : Matrix (Track d) (Track d) ℂ)
  have h1 : Matrix.reindex (threeWireConfigEquiv d).symm (threeWireConfigEquiv d).symm
      (1 : Matrix (Track d) (Track d) ℂ) = 1 := Matrix.reindexLinearEquiv_one ℂ ℂ _
  have h0 : trackReindex (0 : Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ) = 0 := by
    ext i j
    rfl
  simpa only [Matrix.transpose_one, h1, Matrix.mul_one, endpointMatrices_mul_zero, Matrix.transpose_zero,
    h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul] using h

end PEPSProofs.GaugeGrouping
