import PEPSProofs.ReadoutSeedCoisometry
import Mathlib.Analysis.Matrix.Order

/-! Conditional inverse moments of a rectangular Gaussian output. The
Gaussian on the output register is obtained by the actual coisometry. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
private theorem seedGram_coisometry (M : Matrix I J ℂ) (hG : (M * Mᴴ).PosDef) :
    ∃ S : Matrix I I ℂ, ∃ C : Matrix I J ℂ, S.IsHermitian ∧ S * S = M * Mᴴ ∧ C * Cᴴ = 1 ∧ S * C = M := by
  let G := M * Mᴴ
  let S := CFC.sqrt G
  have hS : S.IsHermitian := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hSS : S * S = G := by simpa only [S, pow_two] using CFC.sq_sqrt G hG.posSemidef.nonneg
  have h_unit : IsUnit S := (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp (by
    rw [pow_two, hSS]
    exact hG.isUnit)
  have h_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp h_unit
  let C := S⁻¹ * M
  refine ⟨S, C, hS, hSS, ?_, ?_⟩
  · unfold C
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hS.eq]
    calc
      _ = S⁻¹ * (M * Mᴴ) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by
        change S⁻¹ * G * S⁻¹ = _
        rw [← hSS]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ h_det, Matrix.mul_nonsing_inv _ h_det, one_mul]
  · change S * (S⁻¹ * M) = M
    exact Matrix.mul_nonsing_inv_cancel_left _ _ h_det

private theorem seedSqrtNorm_ge (G S : Matrix I I ℂ) {m : ℝ}
    (hS : S.IsHermitian) (hSS : S * S = G) (h_floor : (G - (m : ℂ) • 1).PosSemidef)
    (x : EuclideanSpace ℂ I) : m * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 := by
  have h_q : 0 ≤ (⟪x, (G - (m : ℂ) • 1).toEuclideanLin x⟫_ℂ).re := by
    have h_eq : ⟪x, (G - (m : ℂ) • 1).toEuclideanLin x⟫_ℂ =
        star x.ofLp ⬝ᵥ ((G - (m : ℂ) • 1) *ᵥ x.ofLp) := by
      simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h_eq]
    exact h_floor.re_dotProduct_nonneg x.ofLp
  have h_square : ‖S.toEuclideanLin x‖ ^ 2 = (⟪x, G.toEuclideanLin x⟫_ℂ).re := by
    rw [@norm_sq_eq_re_inner ℂ, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.eq]
    change (⟪x, (S.toEuclideanLin.comp S.toEuclideanLin) x⟫_ℂ).re = _
    rw [← Matrix.toLpLin_mul_same, hSS]
  rw [h_square]
  simp only [map_sub, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.re_ofReal_mul] at h_q
  have h_self : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [h_self] at h_q
  exact sub_nonneg.mp h_q

/-- A positive spectral floor of the row Gram bounds the inverse fourth
moment of the actual rectangular Gaussian output. -/
theorem seedGaussianOutput_invFourth_bound (M : Matrix I J ℂ) {m : ℝ} (hm : 0 < m)
    (h_floor : (M * Mᴴ - (m : ℂ) • 1).PosSemidef) :
    (∫⁻ x, ENNReal.ofReal ((‖M.toEuclideanLin x‖ ^ 2)⁻¹ ^ 4) ∂stdGaussian (EuclideanSpace ℂ J)) ≤
      ENNReal.ofReal ((m⁻¹) ^ 4) * ∫⁻ y, ENNReal.ofReal ((‖y‖ ^ 2)⁻¹ ^ 4) ∂stdGaussian (EuclideanSpace ℂ I) := by
  have h_pos : ((m : ℂ) • (1 : Matrix I I ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast hm)
  have hG : (M * Mᴴ).PosDef := by simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add h_floor h_pos
  obtain ⟨S, C, hS, hSS, hC, hSC⟩ := seedGram_coisometry M hG
  have h_map := seedCoisometry_measurePreserving C hC
  let f (y : EuclideanSpace ℂ I) := ENNReal.ofReal ((‖y‖ ^ 2)⁻¹ ^ 4)
  have hf : Measurable f := ((((continuous_norm.pow 2).measurable.inv).pow_const 4).ennreal_ofReal)
  have h_pt (x : EuclideanSpace ℂ J) :
      ENNReal.ofReal ((‖M.toEuclideanLin x‖ ^ 2)⁻¹ ^ 4) ≤ ENNReal.ofReal ((m⁻¹) ^ 4) * f (C.toEuclideanLin x) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h_mulVec : M.toEuclideanLin x = S.toEuclideanLin (C.toEuclideanLin x) := by
      change _ = (S.toEuclideanLin.comp C.toEuclideanLin) x
      rw [← Matrix.toLpLin_mul_same, hSC]
    by_cases hx : C.toEuclideanLin x = 0
    · simp [h_mulVec, hx]
    · have hx' : 0 < m * ‖C.toEuclideanLin x‖ ^ 2 := mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hx))
      have h_le : m * ‖C.toEuclideanLin x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2 := by
        rw [h_mulVec]
        exact seedSqrtNorm_ge _ _ hS hSS h_floor _
      have h_inv := (inv_le_inv₀ (hx'.trans_le h_le) hx').mpr h_le
      have h_power := pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg _)) h_inv 4
      simp only [_root_.mul_inv_rev, mul_pow, mul_comm _ (m⁻¹ ^ 4)] at h_power ⊢
      exact h_power
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((m⁻¹) ^ 4) * f (C.toEuclideanLin x) ∂stdGaussian (EuclideanSpace ℂ J) :=
      lintegral_mono h_pt
    _ = _ := by
      have hfC : Measurable (fun x ↦ f (C.toEuclideanLin x)) := hf.comp h_map.measurable
      rw [lintegral_const_mul _ hfC, h_map.lintegral_comp hf]

end PEPSProofs.ReadoutBorn
