import PEPSProofs.ReadoutPurePathMoment

/-! The circular Gaussian amplitudes and mean scale of the pure exterior
specialization of the fully traced three-site seed. -/

open Matrix MeasureTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped BigOperators Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

def pureSeedAmplitude {d : ℕ} (x y : SeedEndpoint d) (z : SeedMiddle d)
    (p : Fin 2 × (Fin 2 × Fin 2)) : ℂ :=
  ∑ b : Fin d × Fin d,
    coordinate b.1 (if p.2.1 = 0 then x.1 else x.2) *
      coordinate (p.1, b) z *
      coordinate b.2 (if p.2.2 = 0 then y.1 else y.2)

def normalizedPurePathSeed {d : ℕ} (x y : SeedEndpoint d) (z : SeedMiddle d) : ℝ :=
  (∑ p, ‖pureSeedAmplitude x y z p‖ ^ 2) / (8 * (d : ℝ) ^ 2)

private theorem sampleEquiv_eq_sqrt_two_mul_coordinate {I : Type*} [Fintype I] (x : Sample I) (i : I) :
    sampleEquiv x i = (Real.sqrt 2 : ℂ) * coordinate i x := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have hc : coordinate i x = (Real.sqrt 2 : ℂ)⁻¹ * sampleEquiv x i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (QICLean.HaarProjection.coordinate_eq x) i
  rw [hc, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem purePathSeed_output_apply {d : ℕ} (x y : SeedEndpoint d) (z : SeedMiddle d)
    (p : Fin 2 × (Fin 2 × Fin 2)) :
    ((purePathSeedMap x y).toEuclideanLin (sampleEquiv z)) p =
      (Real.sqrt 2 : ℂ) ^ 3 * pureSeedAmplitude x y z p := by
  rcases p with ⟨s, i, j⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    purePathSeedMap, Fintype.sum_prod_type, Matrix.kronecker_apply]
  rw [Finset.sum_eq_single s]
  · simp only [Matrix.one_apply_eq, one_mul, seedWishartRows, Matrix.of_apply,
      pureSeedAmplitude, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    change sampleEquiv (if i = 0 then x.1 else x.2) b₁ *
        sampleEquiv (if j = 0 then y.1 else y.2) b₂ * sampleEquiv z (s, b₁, b₂) = _
    simp only [sampleEquiv_eq_sqrt_two_mul_coordinate]
    ring
  · intro t _ ht
    simp only [Matrix.one_apply_ne (Ne.symm ht), zero_mul, Finset.sum_const_zero]
  · simp

theorem purePathSeedNormSq_eq_circular {d : ℕ} (x y : SeedEndpoint d) (z : SeedMiddle d) :
    purePathSeedNormSq x y z = 8 * ∑ p, ‖pureSeedAmplitude x y z p‖ ^ 2 := by
  rw [purePathSeedNormSq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h_sqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [purePathSeed_output_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [show (Real.sqrt 2 ^ 3) ^ 2 = (Real.sqrt 2 ^ 2) ^ 3 by ring, h_sqrt]
  norm_num

theorem normalizedPurePathSeed_eq_raw {d : ℕ} (x y : SeedEndpoint d) (z : SeedMiddle d) :
    normalizedPurePathSeed x y z = purePathSeedNormSq x y z / (64 * (d : ℝ) ^ 2) := by
  rw [normalizedPurePathSeed, purePathSeedNormSq_eq_circular]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The circular Gaussian contraction with three pure exterior vectors has a
finite inverse fourth moment at every bond dimension at least six. -/
theorem normalizedPurePathSeed_inverse_fourth {n : ℕ} (hn : 4 < n) :
    Integrable (fun w : (SeedEndpoint (n + 1) × SeedEndpoint (n + 1)) × SeedMiddle (n + 1) ↦
      (normalizedPurePathSeed w.1.1 w.1.2 w.2)⁻¹ ^ 4)
      (((seedEndpointLaw (n + 1)).prod (seedEndpointLaw (n + 1))).prod (law (Fin 2 × (Fin (n + 1) × Fin (n + 1))))) := by
  have h := (purePathSeed_inverse_fourth hn).const_mul ((64 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ 4)
  convert h using 1
  funext w
  rw [normalizedPurePathSeed_eq_raw, inv_div, div_pow, div_eq_mul_inv, ← inv_pow]

end PEPSProofs.ReadoutBorn
