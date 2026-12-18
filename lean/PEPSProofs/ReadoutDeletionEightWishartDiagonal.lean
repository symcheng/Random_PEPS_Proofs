import PEPSProofs.ReadoutDeletionEightGammaColumns

/-! The rank-one angular comparison for normalized Wishart matrices.
It bounds the inverse trace against any fixed normalized positive
cavity by the inverse moment of one diagonal share. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The pairing of a trace-one cavity with the normalized Gaussian
Wishart matrix. -/
def gaussianWishartNormalizedProbe {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (τ : Matrix I I ℂ) (x : Sample (Fin p × I)) : ℝ :=
  gaussianProbeTrace τ x / gaussianProbeTrace (1 : Matrix I I ℂ) x

/-- Conditional normalized Wishart angular inverse moment, uniformly
over the positive trace-one matrix on the other endpoint. -/
theorem gaussianWishartNormalizedProbe_inverse_nat_le {I : Type*} [Fintype I] [DecidableEq I]
    {p m : ℕ} (hp : m < p) (hI : 1 < Fintype.card I) (τ : Matrix I I ℂ)
    (hτ : τ.PosSemidef) (htrace : τ.trace = 1) :
    (∫⁻ x, ENNReal.ofReal (gaussianWishartNormalizedProbe (p := p) τ x ^ (-(m : ℝ))) ∂law (Fin p × I)) ≤
      ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal ((Nat.choose m j : ℝ) *
        (Real.Gamma (p - (j : ℝ)) / Real.Gamma p) *
        (Real.Gamma ((p * (Fintype.card I - 1) : ℕ) + (j : ℝ)) / Real.Gamma (p * (Fintype.card I - 1) : ℕ))) := by
  let μ := law (Fin p × I)
  let U := hτ.isHermitian.eigenvectorUnitary
  let w := hτ.isHermitian.eigenvalues
  let R := gaussianRotateRows p U
  let Y (i : I) (x : Sample (Fin p × I)) := gaussianArrayColumns (R x) i
  let F (i : I) (x : Sample (Fin p × I)) :=
    gaussianColumnEnergy (Y i x) / ∑ j, gaussianColumnEnergy (Y j x)
  have hW (i : I) : 0 ≤ w i := hτ.eigenvalues_nonneg i
  have hSum : ∑ i, w i = 1 := by
    have h := congrArg Complex.re hτ.isHermitian.trace_eq_sum_eigenvalues
    simpa [htrace, Complex.re_sum, w] using h.symm
  have hDiag : (U : Matrix I I ℂ)ᴴ * τ * (U : Matrix I I ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  have hId : (U : Matrix I I ℂ)ᴴ * (1 : Matrix I I ℂ) * (U : Matrix I I ℂ) = 1 := by
    rw [Matrix.mul_one]
    exact Unitary.coe_star_mul_self U
  have hTau (x : Sample (Fin p × I)) :
      gaussianProbeTrace τ x = ∑ j, w j * gaussianColumnMean (Y j x) := by
    rw [← gaussianProbeTrace_conjugate U τ x, hDiag, gaussianProbeTrace_diagonal]
    rfl
  have hTrace (x : Sample (Fin p × I)) :
      gaussianProbeTrace (1 : Matrix I I ℂ) x = ∑ j, gaussianColumnMean (Y j x) := by
    rw [← gaussianProbeTrace_conjugate U (1 : Matrix I I ℂ) x, hId]
    rw [← Matrix.diagonal_one]
    simpa only [Complex.ofReal_one, gaussianDiagonalProbe, one_mul, Y, R] using
      gaussianProbeTrace_diagonal (fun _ : I ↦ (1 : ℝ)) (R x)
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hLin (x : Sample (Fin p × I)) : gaussianWishartNormalizedProbe τ x = ∑ i, w i * F i x := by
    rw [gaussianWishartNormalizedProbe, hTau, hTrace, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [F, gaussianColumnMean, ← Finset.sum_div, mul_div_assoc]
    rw [div_div_div_cancel_right₀ hp₀.ne']
  have hRot : MeasurePreserving R μ μ := gaussianRotateRows_measurePreserving p U
  have hY (i : I) : MeasurePreserving (Y i) μ (law (Fin p)) :=
    (measurePreserving_eval _ i).comp ((gaussianArrayColumns_measurePreserving p).comp hRot)
  have hPos : ∀ᵐ x ∂μ, ∀ i, 0 < gaussianColumnEnergy (Y i x) := by
    rw [ae_all_iff]
    intro i
    exact (hY i).quasiMeasurePreserving.ae (gaussianColumnEnergy_ae_pos (by omega : 0 < p))
  have hMeas : Measurable (gaussianColumnEnergy : Sample (Fin p) → ℝ) := by
    unfold gaussianColumnEnergy
    simp_rw [norm_coordinate_sq]
    fun_prop
  have hFm (i : I) : Measurable (F i) := (hMeas.comp (hY i).measurable).div
    (Finset.measurable_fun_sum _ fun j _ ↦ hMeas.comp (hY j).measurable)
  let K := ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal ((Nat.choose m j : ℝ) *
    (Real.Gamma (p - (j : ℝ)) / Real.Gamma p) *
    (Real.Gamma ((p * (Fintype.card I - 1) : ℕ) + (j : ℝ)) / Real.Gamma (p * (Fintype.card I - 1) : ℕ)))
  have hMoment (i : I) : (∫⁻ x, ENNReal.ofReal (F i x ^ (-(m : ℝ))) ∂μ) = K := by
    let t (x : Sample (Fin p × I)) := ENNReal.ofReal ((gaussianColumnEnergy (gaussianArrayColumns x i) /
      (∑ j, gaussianColumnEnergy (gaussianArrayColumns x j))) ^ (-(m : ℝ)))
    have hArr (j : I) : Measurable (fun x : Sample (Fin p × I) ↦ gaussianColumnEnergy (gaussianArrayColumns x j)) :=
      hMeas.comp ((measurePreserving_eval _ j).comp (gaussianArrayColumns_measurePreserving p)).measurable
    have htm : Measurable t :=
      (((hArr i).div (Finset.measurable_fun_sum _ fun j _ ↦ hArr j)).pow_const _).ennreal_ofReal
    change (∫⁻ x, t (R x) ∂μ) = K
    rw [hRot.lintegral_comp htm]
    exact gaussianArray_diagonalFraction_inverse_lintegral hp hI i
  calc
    _ ≤ ∫⁻ x, ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (F i x ^ (-(m : ℝ))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPos] with x hx
      rw [hLin]
      have hFpos (i : I) : 0 < F i x :=
        div_pos (hx i) (Finset.sum_pos' (fun j _ ↦ (hx j).le) ⟨i, Finset.mem_univ i, hx i⟩)
      have hJ :
          (∑ i, w i * F i x) ^ (-(m : ℝ)) ≤ ∑ i, w i * F i x ^ (-(m : ℝ)) := by
        simpa only [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast] using
          Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ w (fun i ↦ F i x)
            (fun i _ ↦ hW i) hSum (fun i _ ↦ hFpos i) (-(m : ℤ))
      refine (ENNReal.ofReal_le_ofReal hJ).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hW i) (Real.rpow_nonneg (hFpos i).le _))]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hW i)
    _ = ∑ i, ENNReal.ofReal (w i) * K := by
      have hm (i : I) : Measurable (fun x ↦ ENNReal.ofReal (F i x ^ (-(m : ℝ)))) :=
        ((hFm i).pow_const _).ennreal_ofReal
      rw [lintegral_finsetSum Finset.univ (fun i _ ↦
        (show Measurable (fun x ↦ ENNReal.ofReal (w i) * ENNReal.ofReal (F i x ^ (-(m : ℝ)))) from measurable_const.mul (hm i)))]
      exact Finset.sum_congr rfl fun i _ ↦ (lintegral_const_mul _ (hm i)).trans (congrArg (_ * ·) (hMoment i))
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hW i), hSum, ENNReal.ofReal_one, one_mul]

end PEPSProofs.ReadoutBorn
