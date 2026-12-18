import PEPSProofs.GaugeGroupingRankOne
import PEPSProofs.GaugeGroupingSeparator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The complementary three-wire tests before embedding into the lattice. -/

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius Kronecker

namespace PEPSProofs.GaugeGrouping

variable {d : ℕ} [NeZero d]

abbrev ThreeWireIndex (d : ℕ) := Fin d × BellLabels d

/-- The orthogonal projection onto a three-wire subspace, in product coordinates. -/
noncomputable def testMatrix (S : Submodule ℂ (ThreeWire d)) :
    Matrix (ThreeWireIndex d) (ThreeWireIndex d) ℂ :=
  Matrix.toEuclideanLin.symm S.starProjection.toLinearMap

theorem testMatrix_mul_complement (S : Submodule ℂ (ThreeWire d)) :
    testMatrix S * testMatrix Sᗮ = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [testMatrix, testMatrix, Matrix.toLpLin_mul_same]
  simp only [LinearEquiv.apply_symm_apply, map_zero]
  apply LinearMap.ext
  intro v
  change S.starProjection (Sᗮ.starProjection v) = 0
  have hv : Sᗮ.starProjection v ∈ Sᗮ := by
    rw [Submodule.starProjection_apply]
    exact (Sᗮ.orthogonalProjectionOnto v).property
  rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
  exact S.orthogonalProjectionOnto_eq_zero_iff.mpr hv

theorem testMatrix_mul_outerProduct_mul_complement (S : Submodule ℂ (ThreeWire d))
    (u v : ThreeWire d) :
    testMatrix S * outerProduct u v * testMatrix Sᗮ =
      outerProduct (S.starProjection u) (Sᗮ.starProjection v) := by
  apply Matrix.toEuclideanLin.injective
  have hQ : ContinuousLinearMap.adjoint Sᗮ.starProjection = Sᗮ.starProjection :=
    isSelfAdjoint_starProjection Sᗮ
  simp only [Matrix.toLpLin_mul_same, testMatrix, LinearEquiv.apply_symm_apply,
    toEuclideanLin_outerProduct]
  change ((S.starProjection.comp (InnerProductSpace.rankOne ℂ u v)).comp
    Sᗮ.starProjection).toLinearMap =
    (InnerProductSpace.rankOne ℂ (S.starProjection u) (Sᗮ.starProjection v)).toLinearMap
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp, hQ]

omit [NeZero d] in
theorem threeProduct_outerProduct (x x' : EuclideanSpace ℂ (Fin d))
    (y y' z z' : EuclideanSpace ℂ (ZMod d)) :
    outerProduct x x' ⊗ₖ (outerProduct y y' ⊗ₖ outerProduct z z') =
      outerProduct (threeProduct x y z) (threeProduct x' y' z') := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [Matrix.kronecker_apply, outerProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    threeProduct, WithLp.ofLp_toLp, star_mul]
  ring

omit [NeZero d] in
private theorem threeProduct_real_smul (a b c : ℝ)
    (x : EuclideanSpace ℂ (Fin d)) (y z : EuclideanSpace ℂ (ZMod d)) :
    threeProduct (a • x) (b • y) (c • z) = (a * b * c) • threeProduct x y z := by
  ext ⟨i, j, k⟩
  simp only [threeProduct, PiLp.smul_apply, WithLp.ofLp_toLp, Complex.real_smul,
    Complex.ofReal_mul]
  change ((a : ℂ) * x i) * (((b : ℂ) * y j) * ((c : ℂ) * z k)) =
    ((a : ℂ) * (b : ℂ) * (c : ℂ)) * (x i * (y j * z k))
  ring

private theorem norm_starProjection_threeProduct_lower
    (S : Submodule ℂ (ThreeWire d)) {γ : ℝ}
    (hγ : ∀ (x : EuclideanSpace ℂ (Fin d)) (y z : EuclideanSpace ℂ (ZMod d)),
      ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → γ ≤ ‖S.starProjection (threeProduct x y z)‖)
    (x : EuclideanSpace ℂ (Fin d)) (y z : EuclideanSpace ℂ (ZMod d))
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ‖x‖ * ‖y‖ * ‖z‖ * γ ≤ ‖S.starProjection (threeProduct x y z)‖ := by
  have he := threeProduct_real_smul ‖x‖ ‖y‖ ‖z‖
    (NormedSpace.normalize x) (NormedSpace.normalize y) (NormedSpace.normalize z)
  simp only [NormedSpace.norm_smul_normalize] at he
  rw [he]
  change _ ≤ ‖(S.starProjection.restrictScalars ℝ) ((‖x‖ * ‖y‖ * ‖z‖) •
    threeProduct (NormedSpace.normalize x) (NormedSpace.normalize y) (NormedSpace.normalize z))‖
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hγ _ _ _ (NormedSpace.norm_normalize hx)
    (NormedSpace.norm_normalize hy) (NormedSpace.norm_normalize hz)) (by positivity)

/-- The reference endpoint sandwich retains the uniform lower bound for arbitrary six unit
directions. The coherent product of the two endpoint maps is zero. -/
theorem exists_threeWire_unitRankOne_tests (hd : 2 ≤ d) :
    ∃ (S : Submodule ℂ (ThreeWire d)) (γ : ℝ),
      Module.finrank ℂ S = (d / 2) * d ^ 2 ∧ 0 < γ ∧
      testMatrix S * testMatrix Sᗮ = 0 ∧
      ∀ (x x' : EuclideanSpace ℂ (Fin d)) (y y' z z' : EuclideanSpace ℂ (ZMod d)),
        ‖x‖ = 1 → ‖x'‖ = 1 → ‖y‖ = 1 → ‖y'‖ = 1 → ‖z‖ = 1 → ‖z'‖ = 1 →
        γ ^ 2 ≤ ‖testMatrix S *
          (outerProduct x x' ⊗ₖ (outerProduct y y' ⊗ₖ outerProduct z z')) * testMatrix Sᗮ‖ := by
  obtain ⟨γ, hγ, h⟩ := exists_separatorProjection_gap hd
  refine ⟨separatorSpace d, γ, separatorSpace_finrank, hγ, testMatrix_mul_complement _, ?_⟩
  intro x x' y y' z z' hx hx' hy hy' hz hz'
  rw [threeProduct_outerProduct, testMatrix_mul_outerProduct_mul_complement, norm_outerProduct,
    sq]
  exact mul_le_mul ((h _ _ _ hx hy hz).1) ((h _ _ _ hx' hy' hz').2)
    hγ.le (norm_nonneg _)

/-- No bound on the condition number of any of the three gauges is needed. -/
theorem exists_threeWire_invertibleGauge_tests (hd : 2 ≤ d) :
    ∃ (S : Submodule ℂ (ThreeWire d)) (γ : ℝ),
      Module.finrank ℂ S = (d / 2) * d ^ 2 ∧ 0 < γ ∧
      testMatrix S * testMatrix Sᗮ = 0 ∧
      ∀ (Gx : (Matrix (Fin d) (Fin d) ℂ)ˣ) (Gy Gz : (Matrix (ZMod d) (ZMod d) ℂ)ˣ)
      (i : Fin d) (j k : ZMod d),
        γ ^ 2 ≤ ‖testMatrix S * (gaugeCoordinateProjection Gx i ⊗ₖ
          (gaugeCoordinateProjection Gy j ⊗ₖ gaugeCoordinateProjection Gz k)) * testMatrix Sᗮ‖ := by
  obtain ⟨γ, hγ, h⟩ := exists_separatorProjection_gap hd
  refine ⟨separatorSpace d, γ, separatorSpace_finrank, hγ, testMatrix_mul_complement _, ?_⟩
  intro Gx Gy Gz i j k
  simp only [gaugeCoordinateProjection_eq_outerProduct, threeProduct_outerProduct,
    testMatrix_mul_outerProduct_mul_complement, norm_outerProduct]
  have hket := norm_starProjection_threeProduct_lower (separatorSpace d)
    (fun x y z hx hy hz ↦ (h x y z hx hy hz).1) _ _ _
    (gaugeKet_ne_zero Gx i) (gaugeKet_ne_zero Gy j) (gaugeKet_ne_zero Gz k)
  have hbra := norm_starProjection_threeProduct_lower (separatorSpace d)ᗮ
    (fun x y z hx hy hz ↦ (h x y z hx hy hz).2) _ _ _
    (gaugeBra_ne_zero Gx i) (gaugeBra_ne_zero Gy j) (gaugeBra_ne_zero Gz k)
  have hnorm (G : (Matrix (Fin d) (Fin d) ℂ)ˣ) (i : Fin d) :
      1 ≤ ‖gaugeKet G i‖ * ‖gaugeBra G i‖ := by
    simpa only [gaugeCoordinateProjection_eq_outerProduct, norm_outerProduct]
      using one_le_norm_gaugeCoordinateProjection G i
  have hnorm' (G : (Matrix (ZMod d) (ZMod d) ℂ)ˣ) (i : ZMod d) :
      1 ≤ ‖gaugeKet G i‖ * ‖gaugeBra G i‖ := by
    simpa only [gaugeCoordinateProjection_eq_outerProduct, norm_outerProduct]
      using one_le_norm_gaugeCoordinateProjection G i
  calc
    γ ^ 2 ≤
        (‖gaugeKet Gx i‖ * ‖gaugeBra Gx i‖ *
         (‖gaugeKet Gy j‖ * ‖gaugeBra Gy j‖) *
         (‖gaugeKet Gz k‖ * ‖gaugeBra Gz k‖)) * γ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg γ) (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (hnorm Gx i) (hnorm' Gy j)) (hnorm' Gz k))
    _ = _ := by
      ring
    _ ≤ _ := mul_le_mul hket hbra (by positivity) (norm_nonneg _)

end PEPSProofs.GaugeGrouping
