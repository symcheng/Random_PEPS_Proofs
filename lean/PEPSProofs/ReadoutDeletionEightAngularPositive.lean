import PEPSProofs.ReadoutDeletionEightDimerMoment
import PEPSProofs.ReadoutDeletionEightWishartOverlap

/-! Positive integer moments of the trace-normalized Wishart overlap. -/

open MeasureTheory Matrix TensorPower PermutationRepresentation QICLean.ComplexGaussian
open scoped ENNReal BigOperators MatrixOrder ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private abbrev AngularPair (D a b : ℕ) := Sample (Fin a × Fin D) × Sample (Fin b × Fin D)

private theorem measurable_angular_of_real {D a b k : ℕ} :
    Measurable (fun z : AngularPair D a b ↦
      ENNReal.ofReal ((gaussianWishartAngular z.1 z.2 / D) ^ k)) := by
  have hMat {p : ℕ} (i j : Fin D) :
      Measurable (fun x : Sample (Fin p × Fin D) ↦ gaussianProbeMatrix x i j) := by
    simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  have hTrace {p : ℕ} : Measurable (fun x : Sample (Fin p × Fin D) ↦ (gaussianProbeMatrix x).trace.re) :=
    Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦ hMat i i)
  have hNorm (i j : Fin D) :
      Measurable (fun x : Sample (Fin a × Fin D) ↦ normalizedGaussianWishart x i j) :=
    hTrace.inv.smul (hMat i j)
  have hNum : Measurable (fun z : AngularPair D a b ↦
      gaussianProbeTrace (normalizedGaussianWishart z.1) z.2) := by
    simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      Finset.measurable_fun_sum _ fun j _ ↦ ((hNorm i j).comp measurable_fst).mul ((hMat j i).comp measurable_snd))
  exact ((((hNum.div ((measurable_gaussianProbeTrace _).comp measurable_snd)).const_mul _).div_const _).pow_const _).ennreal_ofReal

private theorem gaussianWishart_overlap_re_factor {D a b : ℕ} (hD : 0 < D)
    (x : Sample (Fin a × Fin D)) (y : Sample (Fin b × Fin D)) :
    (gaussianProbeMatrix x * gaussianProbeMatrix y).trace.re =
      ((D : ℝ) * gaussianWishartRadial x) * ((D : ℝ) * gaussianWishartRadial y) *
        (gaussianWishartAngular x y / D) := by
  let A := gaussianProbeMatrix x
  let B := gaussianProbeMatrix y
  let u := A.trace.re
  let v := B.trace.re
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hAz (h : u = 0) : A = 0 := by
    have hP : A.PosSemidef := gaussianProbeMatrix_posSemidef x
    exact hP.trace_eq_zero_iff.mp
      (Complex.ext h ((Complex.nonneg_iff.mp hP.trace_nonneg).2.symm))
  have hBz (h : v = 0) : B = 0 := by
    have hP : B.PosSemidef := gaussianProbeMatrix_posSemidef y
    exact hP.trace_eq_zero_iff.mp
      (Complex.ext h ((Complex.nonneg_iff.mp hP.trace_nonneg).2.symm))
  unfold gaussianWishartRadial gaussianWishartAngular gaussianWishartNormalizedProbe normalizedGaussianWishart gaussianProbeTrace
  rw [Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  simp only [Fintype.card_fin]
  change (A * B).trace.re = (D * (u / D)) * (D * (v / D)) *
    ((D : ℝ) * (u⁻¹ * (A * B).trace.re / v) / D)
  by_cases hu : u = 0
  · simp [hAz hu, hu]
  by_cases hv : v = 0
  · simp [hBz hv, hv]
  field_simp [hd, hu, hv]

/-- The Gamma shift for the integer-power Wishart moment. -/
def wishartGammaRatio (p D k : ℕ) : ℝ :=
  Real.Gamma ((p * D : ℕ) + (k : ℝ)) / Real.Gamma (p * D : ℕ)

private theorem wishartGammaRatio_pos {p D : ℕ} (hp : 0 < p) (hD : 0 < D) (k : ℕ) :
    0 < wishartGammaRatio p D k := by
  have h : 0 < ((p * D : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp hD
  unfold wishartGammaRatio
  positivity [Real.Gamma_pos_of_pos h, Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg h (Nat.cast_nonneg k))]

private theorem wishartTrace_nat_lintegral {p D : ℕ} (hp : 0 < p) (hD : 0 < D) (k : ℕ) :
    (∫⁻ x : Sample (Fin p × Fin D), ENNReal.ofReal (((D : ℝ) * gaussianWishartRadial x) ^ k)
      ∂law (Fin p × Fin D)) = ENNReal.ofReal (((p : ℝ)⁻¹) ^ k * wishartGammaRatio p D k) := by
  have hpD : 0 < p * Fintype.card (Fin D) := by simpa using Nat.mul_pos hp hD
  have hpD' : 0 < ((p * Fintype.card (Fin D) : ℕ) : ℝ) := by exact_mod_cast hpD
  have hm : Measurable (fun x : Sample (Fin p × Fin D) ↦ ENNReal.ofReal (gaussianWishartRadial x ^ k)) := by
    simp_rw [gaussianWishartRadial_eq_norm_sq]
    exact (((continuous_norm.measurable.pow_const _).div_const _).pow_const _).ennreal_ofReal
  have hSplit (x : Sample (Fin p × Fin D)) :
      ENNReal.ofReal (((D : ℝ) * gaussianWishartRadial x) ^ k) =
        ENNReal.ofReal ((D : ℝ) ^ k) * ENNReal.ofReal (gaussianWishartRadial x ^ k) := by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hSplit]
  rw [lintegral_const_mul (f := fun x ↦ ENNReal.ofReal (gaussianWishartRadial x ^ k)) _ hm]
  have hBase := gaussianWishartRadial_rpow_lintegral (p := p) (I := Fin D) (s := (k : ℝ)) hpD
    (add_pos_of_pos_of_nonneg hpD' (Nat.cast_nonneg k))
  simp_rw [Real.rpow_natCast] at hBase
  rw [hBase, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Fintype.card_fin, Nat.cast_mul, Real.rpow_neg (by positivity), Real.rpow_natCast,
    mul_pow, mul_inv, inv_pow]
  simp only [wishartGammaRatio, Nat.cast_mul]
  have hDk : ((D : ℝ) ^ k) ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast hD.ne')
  field_simp [hDk]

private theorem wishartRawTrace_pow_lintegral {a b D : ℕ} (k : ℕ) :
    (∫⁻ z : AngularPair D a b,
      ENNReal.ofReal ((gaussianProbeMatrix z.1 * gaussianProbeMatrix z.2).trace.re ^ k)
      ∂(law (Fin a × Fin D)).prod (law (Fin b × Fin D))) =
    ENNReal.ofReal ((((a : ℝ)⁻¹) ^ k * ((b : ℝ)⁻¹) ^ k) *
      (∑ l : IrrepLabel (Equiv.Perm (Fin k)),
        fixScalar a l * fixScalar b l * ((l.dim : ℂ) * multiplicity (copyPerm (Fin D) k) l)).re) := by
  let μ := (law (Fin a × Fin D)).prod (law (Fin b × Fin D))
  let f (z : AngularPair D a b) := (gaussianProbeMatrix z.1 * gaussianProbeMatrix z.2).trace
  have hNonneg (z : AngularPair D a b) : 0 ≤ f z :=
    (gaussianProbeMatrix_posSemidef z.1).trace_mul_nonneg (gaussianProbeMatrix_posSemidef z.2)
  have hRe (z : AngularPair D a b) : (↑((f z).re) : ℂ) = f z :=
    Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp (hNonneg z)).2)
  have hPow (z : AngularPair D a b) : (f z ^ k).re = (f z).re ^ k := by
    calc
      _ = (((f z).re : ℂ) ^ k).re := by rw [hRe z]
      _ = _ := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hInt : Integrable (fun z ↦ f z ^ k) μ := gaussianProbeMatrix_overlap_pow_integrable k
  have hRealInt : Integrable (fun z ↦ (f z).re ^ k) μ := by
    simp_rw [← hPow]
    exact Complex.reCLM.integrable_comp hInt
  change (∫⁻ z, ENNReal.ofReal ((f z).re ^ k) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hRealInt (ae_of_all _ fun z ↦ pow_nonneg
    (Complex.nonneg_iff.mp (hNonneg z)).1 _)]
  simp_rw [← hPow]
  have hr := Complex.reCLM.integral_comp_comm hInt
  change (∫ z, (f z ^ k).re ∂μ) = (∫ z, f z ^ k ∂μ).re at hr
  rw [hr, show (∫ z, f z ^ k ∂μ) = _ from gaussianProbeMatrix_overlap_pow_integral k]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- The positive integer moment of the trace product of two independent
trace-one Wishart matrices is the Schur sector sum divided by the
two Gamma ratios. -/
theorem gaussianWishartAngular_normalized_nat_lintegral {a b D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (k : ℕ) :
    (∫⁻ z : AngularPair D a b, ENNReal.ofReal ((gaussianWishartAngular z.1 z.2 / D) ^ k)
      ∂(law (Fin a × Fin D)).prod (law (Fin b × Fin D))) =
      ENNReal.ofReal
        ((∑ l : IrrepLabel (Equiv.Perm (Fin k)),
          fixScalar a l * fixScalar b l * ((l.dim : ℂ) * multiplicity (copyPerm (Fin D) k) l)).re /
          (wishartGammaRatio a D k * wishartGammaRatio b D k)) := by
  let _ : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  let _ : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  let μ := (law (Fin a × Fin D)).prod (law (Fin b × Fin D))
  let W (z : AngularPair D a b) := ENNReal.ofReal ((gaussianWishartAngular z.1 z.2 / D) ^ k)
  let f (p : ℕ) (t : ℝ) := ENNReal.ofReal (((D : ℝ) * (t ^ 2 / (2 * p * D))) ^ k)
  have hf (p : ℕ) : Measurable (f p) :=
    ((((measurable_id'.pow_const (2 : ℕ)).div_const _).const_mul _).pow_const _).ennreal_ofReal
  have hW : Measurable W := measurable_angular_of_real
  have hF := gaussianLaw_prod_radial_angular_lintegral (f a) (f b) W (hf a) (hf b) hW
    (fun r hr x y ↦ by simp only [W, (gaussianWishartAngular_real_smul hr.ne' x y).1])
    (fun r hr x y ↦ by simp only [W, (gaussianWishartAngular_real_smul hr.ne' x y).2])
  have hTrace (p : ℕ) (x : Sample (Fin p × Fin D)) :
      f p ‖x‖ = ENNReal.ofReal (((D : ℝ) * gaussianWishartRadial x) ^ k) := by
    simp only [f, gaussianWishartRadial_eq_norm_sq, Fintype.card_fin]
  have hProd (z : AngularPair D a b) : (f a ‖z.1‖ * f b ‖z.2‖) * W z =
      ENNReal.ofReal ((gaussianProbeMatrix z.1 * gaussianProbeMatrix z.2).trace.re ^ k) := by
    have hR {p : ℕ} (x : Sample (Fin p × Fin D)) :
        0 ≤ ((D : ℝ) * gaussianWishartRadial x) ^ k := by
      rw [gaussianWishartRadial_eq_norm_sq]
      positivity
    simp only [hTrace, W]
    rw [← ENNReal.ofReal_mul (hR z.1), ← ENNReal.ofReal_mul (mul_nonneg (hR z.1) (hR z.2)),
      ← mul_pow, ← mul_pow, ← gaussianWishart_overlap_re_factor hD]
  simp_rw [hProd, hTrace] at hF
  rw [wishartRawTrace_pow_lintegral, wishartTrace_nat_lintegral ha hD,
    wishartTrace_nat_lintegral hb hD] at hF
  let A := ((a : ℝ)⁻¹) ^ k
  let B := ((b : ℝ)⁻¹) ^ k
  let G := wishartGammaRatio a D k * wishartGammaRatio b D k
  let T := (∑ l : IrrepLabel (Equiv.Perm (Fin k)),
      fixScalar a l * fixScalar b l * ((l.dim : ℂ) * multiplicity (copyPerm (Fin D) k) l)).re
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hG : 0 < G := mul_pos (wishartGammaRatio_pos ha hD k) (wishartGammaRatio_pos hb hD k)
  let c := ENNReal.ofReal (A * B * G)
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (mul_pos hA hB) hG)
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hScalars :
      ENNReal.ofReal (A * wishartGammaRatio a D k) * ENNReal.ofReal (B * wishartGammaRatio b D k) = c := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hA.le (wishartGammaRatio_pos ha hD k).le)]
    unfold c G
    ring_nf
  change ENNReal.ofReal (A * B * T) = _ at hF
  rw [hScalars] at hF
  have hTarget : ENNReal.ofReal (A * B * T) = c * ENNReal.ofReal (T / G) := by
    unfold c
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA.le hB.le) hG.le)]
    congr 1
    field_simp [hG.ne']
  change (∫⁻ z, W z ∂μ) = ENNReal.ofReal (T / G)
  calc
    _ = c⁻¹ * (c * ∫⁻ z, W z ∂μ) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
    _ = c⁻¹ * (c * ENNReal.ofReal (T / G)) := by rw [← hF, hTarget]
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]

end PEPSProofs.ReadoutBorn
