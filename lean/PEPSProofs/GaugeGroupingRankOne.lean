import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The norm of a rank-one matrix, including oblique coordinate projections. -/

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The matrix of the rank-one operator with ket `u` and bra `v`. -/
def outerProduct (u : EuclideanSpace ℂ I) (v : EuclideanSpace ℂ J) : Matrix I J ℂ :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)

theorem norm_outerProduct (u : EuclideanSpace ℂ I) (v : EuclideanSpace ℂ J) :
    ‖outerProduct u v‖ = ‖u‖ * ‖v‖ := by
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp_rw [outerProduct, Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star,
    Real.rpow_two, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

section Gauge

variable [DecidableEq I]

/-- The coordinate projector conjugated by an arbitrary invertible matrix. -/
def gaugeCoordinateProjection (G : (Matrix I I ℂ)ˣ) (j : I) : Matrix I I ℂ :=
  (G : Matrix I I ℂ) * Matrix.vecMulVec (Pi.single j 1) (Pi.single j 1) *
    (↑(G⁻¹) : Matrix I I ℂ)

/-- Left vector of the oblique projector after conjugation. -/
def gaugeKet (G : (Matrix I I ℂ)ˣ) (j : I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 ((G : Matrix I I ℂ) *ᵥ Pi.single j 1)

/-- The vector having the right row of the oblique projector as its adjoint. -/
def gaugeBra (G : (Matrix I I ℂ)ˣ) (j : I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (star (Pi.single j 1 ᵥ* (↑(G⁻¹) : Matrix I I ℂ)))

theorem gaugeCoordinateProjection_eq_outerProduct (G : (Matrix I I ℂ)ˣ) (j : I) :
    gaugeCoordinateProjection G j = outerProduct (gaugeKet G j) (gaugeBra G j) := by
  simp only [gaugeCoordinateProjection, outerProduct, gaugeKet, gaugeBra, WithLp.ofLp_toLp,
    star_star, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

theorem gaugeBra_inner_gaugeKet (G : (Matrix I I ℂ)ˣ) (j : I) :
    ⟪gaugeBra G j, gaugeKet G j⟫_ℂ = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [gaugeBra, gaugeKet, WithLp.ofLp_toLp, star_star, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, single_dotProduct]
  simp

omit [DecidableEq I] in
theorem toEuclideanLin_outerProduct [DecidableEq J]
    (u : EuclideanSpace ℂ I) (v : EuclideanSpace ℂ J) :
    (outerProduct u v).toEuclideanLin = ↑(InnerProductSpace.rankOne ℂ u v) := by
  apply Matrix.toEuclideanLin.symm.injective
  rw [LinearEquiv.symm_apply_apply, InnerProductSpace.symm_toEuclideanLin_rankOne]
  rfl

theorem gaugeCoordinateProjection_toEuclideanLin (G : (Matrix I I ℂ)ˣ) (j : I) :
    (gaugeCoordinateProjection G j).toEuclideanLin =
      ↑(InnerProductSpace.rankOne ℂ (gaugeKet G j) (gaugeBra G j)) := by
  rw [gaugeCoordinateProjection_eq_outerProduct, toEuclideanLin_outerProduct]

theorem gaugeKet_ne_zero (G : (Matrix I I ℂ)ˣ) (j : I) : gaugeKet G j ≠ 0 := by
  intro h
  simpa [h] using gaugeBra_inner_gaugeKet G j

theorem gaugeBra_ne_zero (G : (Matrix I I ℂ)ˣ) (j : I) : gaugeBra G j ≠ 0 := by
  intro h
  simpa [h] using gaugeBra_inner_gaugeKet G j

/-- The gauged coordinate projector fixes its nonzero ket. -/
theorem gaugeCoordinateProjection_fixes_gaugeKet (G : (Matrix I I ℂ)ˣ) (j : I) :
    (gaugeCoordinateProjection G j).toEuclideanLin (gaugeKet G j) = gaugeKet G j := by
  rw [gaugeCoordinateProjection_toEuclideanLin]
  simp [gaugeBra_inner_gaugeKet]

/-- A conjugated coordinate projector has Frobenius norm at least one. -/
theorem one_le_norm_gaugeCoordinateProjection (G : (Matrix I I ℂ)ˣ) (j : I) :
    1 ≤ ‖gaugeCoordinateProjection G j‖ := by
  rw [gaugeCoordinateProjection_eq_outerProduct, norm_outerProduct, mul_comm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (gaugeBra G j) (gaugeKet G j)
  rwa [gaugeBra_inner_gaugeKet, norm_one] at h

/-- For this rank-one matrix, its Euclidean operator norm equals its Frobenius norm. -/
theorem opNorm_gaugeCoordinateProjection (G : (Matrix I I ℂ)ˣ) (j : I) :
    ‖((gaugeCoordinateProjection G j).toEuclideanLin).toContinuousLinearMap‖ =
      ‖gaugeCoordinateProjection G j‖ := by
  rw [gaugeCoordinateProjection_eq_outerProduct, toEuclideanLin_outerProduct]
  rw [norm_outerProduct]
  exact InnerProductSpace.norm_rankOne (𝕜 := ℂ) (gaugeKet G j) (gaugeBra G j)

end Gauge

end PEPSProofs.GaugeGrouping
