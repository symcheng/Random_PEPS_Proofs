import PEPSProofs.ReadoutGaussianSeedSplit
import QICLean.Probability.HaarProjection

/-! The two-row Wishart Schur complement in the actual Gaussian row law. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexConjugate InnerProductSpace BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {n : ℕ}

/-- Rotating an entire Gaussian row by a fixed unitary preserves its law. -/
def rotateSeedRow (U : Matrix.unitaryGroup (Fin n) ℂ) : Sample (Fin n) ≃ₗᵢ[ℝ] Sample (Fin n) :=
  sampleEquiv.trans ((starAction U⁻¹).trans sampleEquiv.symm)

theorem rotateSeedRow_measurePreserving (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (rotateSeedRow U) (law (Fin n)) (law (Fin n)) :=
  ⟨(rotateSeedRow U).continuous.measurable, stdGaussian_map _⟩

theorem sampleEquiv_rotateSeedRow (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Sample (Fin n)) :
    sampleEquiv (rotateSeedRow U x) = unitaryAction U (sampleEquiv x) := by
  simp only [rotateSeedRow, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  change unitaryAction (U⁻¹)⁻¹ (sampleEquiv x) = _
  rw [inv_inv]

/-- The first row, conditional on its value, can be rotated onto the first
coordinate while preserving the original law of an independent second row. -/
theorem exists_rotateSeedRow_aligned (x : Sample (Fin (n + 1))) (hx : 0 < ‖x‖) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      sampleEquiv (rotateSeedRow U x) = (‖x‖ : ℂ) • EuclideanSpace.single 0 (1 : ℂ) := by
  let y := sampleEquiv x
  let u := ((‖x‖ : ℂ)⁻¹) • y
  let e₀ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hy : ‖y‖ = ‖x‖ := (sampleEquiv (ι := Fin (n + 1))).norm_map x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hy, Complex.norm_real, hx.ne']
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨U, hU⟩ := exists_unitary_mulVec_eq hu he₀
  have hU' : unitaryAction U u = e₀ := WithLp.ofLp_injective 2 hU
  have hu' : y = (‖x‖ : ℂ) • u := by
    have h_ne : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp [u, smul_smul, h_ne]
  refine ⟨U, ?_⟩
  rw [sampleEquiv_rotateSeedRow]
  change unitaryAction U y = _
  rw [hu', map_smul, hU']

/-- Trace of the raw two-row Gram. The raw complex rows are `sqrt 2` times
the standard circular coordinates, a deterministic factor. -/
def seedWishartTrace (x y : Sample (Fin n)) : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2

/-- Determinant of the same two-row Gram. -/
def seedWishartDet (x y : Sample (Fin n)) : ℝ :=
  ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪sampleEquiv x, sampleEquiv y⟫_ℂ‖ ^ 2

/-- The trace of the inverse two-row Gram on the nonsingular event. -/
def seedWishartInvTrace (x y : Sample (Fin n)) : ℝ := seedWishartTrace x y / seedWishartDet x y

theorem seedWishartInvTrace_joint_rotate (U : Matrix.unitaryGroup (Fin n) ℂ) (x y : Sample (Fin n)) :
    seedWishartInvTrace (rotateSeedRow U x) (rotateSeedRow U y) = seedWishartInvTrace x y := by
  simp only [seedWishartInvTrace, seedWishartTrace, seedWishartDet, LinearIsometryEquiv.norm_map,
    sampleEquiv_rotateSeedRow, LinearIsometryEquiv.inner_map_map]

theorem seedWishartDet_joint_rotate (U : Matrix.unitaryGroup (Fin n) ℂ) (x y : Sample (Fin n)) :
    seedWishartDet (rotateSeedRow U x) (rotateSeedRow U y) = seedWishartDet x y := by
  simp only [seedWishartDet, LinearIsometryEquiv.norm_map, sampleEquiv_rotateSeedRow,
    LinearIsometryEquiv.inner_map_map]

theorem seedRow_norm_sq {p : ℕ} (x : Sample (Fin p)) : ‖x‖ ^ 2 = 2 * gaussianColumnEnergy x := by
  simp only [gaussianColumnEnergy, norm_coordinate_sq, ← Finset.sum_div,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

/-- Squared raw norm of the first coordinate block. -/
def seedHeadEnergy {n : ℕ} (y : Sample (Fin (n + 1))) : ℝ := 2 * gaussianColumnEnergy (seedRowSplit y).2

/-- Squared raw norm of the orthogonal coordinate block after the first
coordinate has been removed. -/
def seedTailEnergy {n : ℕ} (y : Sample (Fin (n + 1))) : ℝ := 2 * gaussianColumnEnergy (seedRowSplit y).1

theorem seedRow_norm_sq_split {n : ℕ} (y : Sample (Fin (n + 1))) :
    ‖y‖ ^ 2 = seedHeadEnergy y + seedTailEnergy y := by
  rw [seedRow_norm_sq, seedRowSplit_energy, seedHeadEnergy, seedTailEnergy]
  ring

private theorem sampleEquiv_head_norm_sq (y : Sample (Fin (n + 1))) :
    ‖sampleEquiv y (0 : Fin (n + 1))‖ ^ 2 = seedHeadEnergy y := by
  unfold seedHeadEnergy
  simp only [gaussianColumnEnergy, Fin.sum_univ_one, seedRowSplit_head_coordinate]
  have hcoord := congrFun (coordinate_eq y) (0 : Fin (n + 1))
  simp only [Pi.smul_apply, smul_eq_mul] at hcoord
  rw [hcoord, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The normalized product term in the Schur complement after the first
row is aligned. -/
theorem seedWishartDet_aligned (x y : Sample (Fin (n + 1)))
    (hx : sampleEquiv x = (‖x‖ : ℂ) • EuclideanSpace.single 0 (1 : ℂ)) :
    seedWishartDet x y = ‖x‖ ^ 2 * seedTailEnergy y := by
  unfold seedWishartDet
  rw [hx, inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, norm_norm, mul_pow, sampleEquiv_head_norm_sq, seedRow_norm_sq_split y]
  ring

theorem seedWishartInvTrace_aligned (x y : Sample (Fin (n + 1)))
    (hx : sampleEquiv x = (‖x‖ : ℂ) • EuclideanSpace.single 0 (1 : ℂ)) :
    seedWishartInvTrace x y = (‖x‖ ^ 2 + seedHeadEnergy y + seedTailEnergy y) / (‖x‖ ^ 2 * seedTailEnergy y) := by
  rw [seedWishartInvTrace, seedWishartTrace, seedWishartDet_aligned x y hx, seedRow_norm_sq_split y, add_assoc]

end PEPSProofs.ReadoutBorn
