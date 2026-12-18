import PEPSProofs.GaugeGroupingNormalizedRecords
import PEPSProofs.GaugeGroupingEndpointAlgebra

/-! Normalize each arbitrary gauge projector into independent unit directions on its wire. -/

open TNLean.PEPS ManyBody Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

/-- Conjugate a coordinate vector, keeping its Euclidean norm. -/
def conjugateDirection {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (star u.ofLp)

theorem norm_conjugateDirection {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I) :
    ‖conjugateDirection u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [conjugateDirection]

theorem outerProduct_transpose_conjugate {I J : Type*} [Fintype I] [Fintype J]
    (u : EuclideanSpace ℂ I) (v : EuclideanSpace ℂ J) :
    (outerProduct u v)ᵀ = outerProduct (conjugateDirection v) (conjugateDirection u) := by
  ext i j
  simp [outerProduct, conjugateDirection, Matrix.vecMulVec_apply, mul_comm]

omit [NeZero d] in
open scoped Matrix.Norms.L2Operator in
private theorem normalizedCoordinateProjection_outerProduct
    (G : (Matrix (Fin d) (Fin d) ℂ)ˣ) (j : Fin d) :
    ∃ x y : EuclideanSpace ℂ (Fin d), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ((‖gaugeCoordinateProjection G j‖ : ℂ)⁻¹) • gaugeCoordinateProjection G j = outerProduct x y := by
  let u := gaugeKet G j
  let v := gaugeBra G j
  exact ⟨NormedSpace.normalize u, NormedSpace.normalize v,
    NormedSpace.norm_normalize (gaugeKet_ne_zero G j), NormedSpace.norm_normalize (gaugeBra_ne_zero G j), by
    change ((‖(gaugeCoordinateProjection G j).toEuclideanLin.toContinuousLinearMap‖ : ℂ)⁻¹) •
        gaugeCoordinateProjection G j = outerProduct (NormedSpace.normalize u) (NormedSpace.normalize v)
    rw [opNorm_gaugeCoordinateProjection, gaugeCoordinateProjection_eq_outerProduct, norm_outerProduct]
    ext a b
    simp only [outerProduct, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Complex.ofReal_mul, _root_.mul_inv_rev, NormedSpace.normalize, WithLp.ofLp_smul, Pi.smul_apply,
      Pi.star_apply, Complex.real_smul, Complex.ofReal_inv, Complex.star_def, u, v]
    rw [map_mul, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    ring⟩

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V}

omit [NeZero d] in
/-- On a selected bond every normalized oblique projector is a unit ket times a unit bra. -/
theorem normalizedWireRecords_outerProduct {k : ℕ} (b : Fin k ↪ Edge Γ)
    (G : Edge Γ → (Matrix (Fin d) (Fin d) ℂ)ˣ) (z : Fin k → Fin d) (i : Fin k) :
    ∃ x y : EuclideanSpace ℂ (Fin d), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      normalizedWireRecords b G z (b i) = outerProduct x y := by
  classical
  have he : b i ∈ Finset.univ.map b := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  unfold normalizedWireRecords wireRecordProjectors selectedGaugeProjectors
  rw [dite_eq_left he]
  exact normalizedCoordinateProjection_outerProduct _ _

end PEPSProofs.GaugeGrouping
