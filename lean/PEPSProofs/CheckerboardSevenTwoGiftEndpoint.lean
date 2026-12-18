import PEPSProofs.CheckerboardSevenGiftMoments
import PEPSProofs.ReadoutWishartGram
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative

/-! The dimension-seven two-gift singleton inverse moment.

The independent two-row Wishart densities enter the recipient's angular
moments through their two determinants. Exact Gaussian determinant
moments and the generating-function recurrence give the rational angular
table. The existing Taylor, beta, and Gamma bounds then charge the
original Gaussian readout at the routing endpoint. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators Matrix ComplexOrder MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem measurable_columnEnergy (p : ℕ) :
    Measurable (gaussianColumnEnergy : Sample (Fin p) → ℝ) := by
  change Measurable (fun x : Sample (Fin p) ↦ gaussianColumnEnergy x)
  simp only [gaussianColumnEnergy, norm_coordinate_sq]
  fun_prop

private theorem columnEnergy_nat_lintegral {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (∫⁻ x : Sample (Fin p), ENNReal.ofReal (gaussianColumnEnergy x ^ k) ∂law (Fin p)) =
      ENNReal.ofReal (p.ascFactorial k : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hGamma : Real.Gamma ((p : ℝ) + k) / Real.Gamma p = (p.ascFactorial k : ℝ) := by
    simpa only [wishartGammaRatio, Nat.mul_one] using
      wishartGammaRatio_eq_ascFactorial (p := p) (D := 1) (by simpa using hp) k
  have h := (gaussianColumnEnergy_measurePreserving_gamma hp).lintegral_comp
    (((measurable_id' (α := ℝ)).pow_const k).ennreal_ofReal)
  change (∫⁻ x : Sample (Fin p), ENNReal.ofReal (gaussianColumnEnergy x ^ k) ∂law (Fin p)) =
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ k) ∂gammaMeasure p 1 at h
  rw [h]
  simpa only [Real.rpow_natCast, hGamma] using
    readoutGamma_rpow_lintegral (s := (k : ℝ)) hp' (by positivity)

private theorem rawNorm_nat_lintegral {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (∫⁻ x : Sample (Fin p), ENNReal.ofReal ((‖x‖ ^ 2) ^ k) ∂law (Fin p)) =
      ENNReal.ofReal ((2 : ℝ) ^ k * (p.ascFactorial k : ℝ)) := by
  simp_rw [seedRow_norm_sq, mul_pow, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ k by positivity)]
  rw [lintegral_const_mul _ ((measurable_columnEnergy p).pow_const _).ennreal_ofReal,
    columnEnergy_nat_lintegral hp k]

private theorem measurable_seedDet (p : ℕ) :
    Measurable (fun z : Sample (Fin p) × Sample (Fin p) ↦ seedWishartDet z.1 z.2) := by
  unfold seedWishartDet
  have h₁ : Continuous (fun z : Sample (Fin p) × Sample (Fin p) ↦
      QICLean.HaarProjection.sampleEquiv z.1) :=
    QICLean.HaarProjection.sampleEquiv.continuous.comp continuous_fst
  have h₂ : Continuous (fun z : Sample (Fin p) × Sample (Fin p) ↦
      QICLean.HaarProjection.sampleEquiv z.2) :=
    QICLean.HaarProjection.sampleEquiv.continuous.comp continuous_snd
  fun_prop

/-- Integer moments of the raw two-row Gaussian determinant. Aligning one
row makes the determinant a product of independent squared Gaussian
lengths of respective complex dimensions `n+1` and `n`. -/
theorem seedWishartDet_nat_lintegral {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∫⁻ z : Sample (Fin (n + 1)) × Sample (Fin (n + 1)),
      ENNReal.ofReal (seedWishartDet z.1 z.2 ^ k)
        ∂(law (Fin (n + 1))).prod (law (Fin (n + 1)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * ((n + 1).ascFactorial k : ℝ) * (n.ascFactorial k : ℝ)) := by
  let μ := law (Fin (n + 1))
  let F (z : Sample (Fin (n + 1)) × Sample (Fin (n + 1))) :=
    ENNReal.ofReal (seedWishartDet z.1 z.2 ^ k)
  let T := ENNReal.ofReal ((2 : ℝ) ^ k * (n.ascFactorial k : ℝ))
  have hMeas : Measurable F := ((measurable_seedDet (n + 1)).pow_const _).ennreal_ofReal
  have hTail : (∫⁻ y : Sample (Fin (n + 1)), ENNReal.ofReal (seedTailEnergy y ^ k) ∂μ) = T := by
    let f (x : Sample (Fin n)) := ENNReal.ofReal ((2 * gaussianColumnEnergy x) ^ k)
    have hf : Measurable f := (((measurable_columnEnergy n).const_mul _).pow_const _).ennreal_ofReal
    change (∫⁻ y, f ((seedRowSplit y).1) ∂μ) = T
    have hP : MeasurePreserving (fun y : Sample (Fin (n + 1)) ↦ (seedRowSplit y).1)
        μ (law (Fin n)) := measurePreserving_fst.comp (seedRowSplit_measurePreserving n)
    rw [hP.lintegral_comp hf]
    unfold f T
    simp_rw [mul_pow, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ k by positivity)]
    rw [lintegral_const_mul _ ((measurable_columnEnergy n).pow_const _).ennreal_ofReal,
      columnEnergy_nat_lintegral hn k]
  have hSlice : ∀ᵐ x ∂μ, (∫⁻ y, F (x, y) ∂μ) = ENNReal.ofReal ((‖x‖ ^ 2) ^ k) * T := by
    filter_upwards [gaussianColumnEnergy_ae_pos (by omega : 0 < n + 1)] with x hx
    have hx' : 0 < ‖x‖ := by
      have hSq : 0 < ‖x‖ ^ 2 := by rw [seedRow_norm_sq]; positivity
      rcases (norm_nonneg x).eq_or_lt with h | h
      · rw [← h, zero_pow (by decide : 2 ≠ 0)] at hSq
        exact (lt_irrefl 0 hSq).elim
      · exact h
    obtain ⟨U, hU⟩ := exists_rotateSeedRow_aligned x hx'
    let x₀ := rotateSeedRow U x
    have hMeasY : Measurable (fun y : Sample (Fin (n + 1)) ↦ F (x₀, y)) :=
      hMeas.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ y, F (x₀, rotateSeedRow U y) ∂μ := by simp only [F, x₀, seedWishartDet_joint_rotate]
      _ = ∫⁻ y, F (x₀, y) ∂μ := (rotateSeedRow_measurePreserving U).lintegral_comp hMeasY
      _ = _ := by
        have hU' : QICLean.HaarProjection.sampleEquiv x₀ =
            (‖x₀‖ : ℂ) • EuclideanSpace.single 0 (1 : ℂ) := by
          simpa only [x₀, LinearIsometryEquiv.norm_map] using hU
        have hTailEnergy : Measurable (fun y : Sample (Fin (n + 1)) ↦
            gaussianColumnEnergy (seedRowSplit y).1) :=
          (measurable_columnEnergy n).comp (seedRowSplit_measurePreserving n).measurable.fst
        have hMeasTail : Measurable (fun y : Sample (Fin (n + 1)) ↦ ENNReal.ofReal (seedTailEnergy y ^ k)) :=
          ((hTailEnergy.const_mul (2 : ℝ)).pow_const k).ennreal_ofReal
        simp_rw [F, seedWishartDet_aligned _ _ hU', mul_pow,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ (‖x₀‖ ^ 2) ^ k by positivity)]
        rw [lintegral_const_mul _ hMeasTail, hTail]
        simp only [x₀, LinearIsometryEquiv.norm_map]
  change (∫⁻ z, F z ∂μ.prod μ) = _
  rw [lintegral_prod F hMeas.aemeasurable, lintegral_congr_ae hSlice, lintegral_mul_const _ (by fun_prop),
    rawNorm_nat_lintegral (by omega : 0 < n + 1) k]
  unfold T
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hTwo : (2 : ℝ) ^ k * 2 ^ k = 2 ^ (2 * k) := by
    rw [← mul_pow, pow_mul]
    norm_num
  calc
    _ = ((2 : ℝ) ^ k * 2 ^ k) * ((n + 1).ascFactorial k : ℝ) * (n.ascFactorial k : ℝ) := by ring
    _ = _ := by rw [hTwo]


private def twoColumns {p : ℕ} (z : Sample (Fin p × Fin 2)) : Sample (Fin p) × Sample (Fin p) :=
  (gaussianArrayColumns z 0, gaussianArrayColumns z 1)

private theorem twoColumns_measurePreserving (p : ℕ) :
    MeasurePreserving (twoColumns (p := p)) (law (Fin p × Fin 2)) ((law (Fin p)).prod (law (Fin p))) :=
  (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ law (Fin p))).comp (gaussianArrayColumns_measurePreserving p)

private theorem seedWishartGram_eq_probeMatrix {p : ℕ} (hp : 0 < p) (z : Sample (Fin p × Fin 2)) :
    seedWishartGram (twoColumns z).1 (twoColumns z).2 = (2 * (p : ℝ)) • gaussianProbeMatrix z := by
  open QICLean.HaarProjection in
  have hcoord (i : Fin 2) (j : Fin p) :
      sampleEquiv (gaussianArrayColumns z i) j = (Real.sqrt 2 : ℂ) * coordinate (j, i) z := by
    have h := congrFun (coordinate_eq (gaussianArrayColumns z i)) j
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have hcol : coordinate j (gaussianArrayColumns z i) = coordinate (j, i) z := by
      simp only [coordinate_apply, gaussianArrayColumns]
    rw [hcol] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hRows (i : Fin 2) (j : Fin p) :
      seedWishartRows (twoColumns z).1 (twoColumns z).2 i j =
        (Real.sqrt 2 : ℂ) * coordinate (j, i) z := by
    fin_cases i <;> simp [seedWishartRows, twoColumns, hcoord]
  ext i j
  simp only [seedWishartGram, Matrix.mul_apply, Matrix.conjTranspose_apply, hRows, Complex.star_def, map_mul,
    Complex.conj_ofReal, gaussianProbeMatrix_apply, gaussianSiteEntry, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have hr : ((Real.sqrt 2 : ℂ) * Real.sqrt 2) = 2 := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp_rw [show ∀ v w : ℂ, ((Real.sqrt 2 : ℂ) * v) * (Real.sqrt 2 * w) = 2 * (v * w) by
      intro v w
      rw [show ((Real.sqrt 2 : ℂ) * v) * (Real.sqrt 2 * w) =
        ((Real.sqrt 2 : ℂ) * Real.sqrt 2) * (v * w) by ring, hr],
    ← Finset.mul_sum]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hp']

private theorem traceNormalized_seedGram_eq {p : ℕ} (hp : 0 < p) (z : Sample (Fin p × Fin 2)) :
    traceNormalized (seedWishartGram (twoColumns z).1 (twoColumns z).2) =
      normalizedGaussianWishart z := by
  rw [seedWishartGram_eq_probeMatrix hp]
  unfold traceNormalized normalizedGaussianWishart
  rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_smul, _root_.mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ (by positivity : (2 * (p : ℝ)) ≠ 0), mul_one]

private theorem seedGram_trace_eq_norm {p : ℕ} (hp : 0 < p) (z : Sample (Fin p × Fin 2)) :
    (seedWishartGram (twoColumns z).1 (twoColumns z).2).trace.re = ‖z‖ ^ 2 := by
  rw [seedWishartGram_eq_probeMatrix hp, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have h := gaussianWishartRadial_eq_norm_sq z
  rw [gaussianWishartRadial, Fintype.card_fin, Nat.cast_ofNat] at h
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hp'] at h
  linarith

private theorem traceNormalized_det_re {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.trace.re ≠ 0) :
    M.det.re = M.trace.re ^ 2 * (traceNormalized M).det.re := by
  change M.det.re = M.trace.re ^ 2 * ((((M.trace.re⁻¹ : ℝ) : ℂ) • M).det.re)
  rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  field_simp [h]

private theorem measurable_normalizedDet {p : ℕ} :
    Measurable (fun z : Sample (Fin p × Fin 2) ↦ (normalizedGaussianWishart z).det.re) := by
  have hMat (i j : Fin 2) : Measurable (fun z : Sample (Fin p × Fin 2) ↦ gaussianProbeMatrix z i j) := by
    simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  have hTr : Measurable (fun z : Sample (Fin p × Fin 2) ↦ (gaussianProbeMatrix z).trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦ hMat i i)
  have hNorm (i j : Fin 2) : Measurable (fun z : Sample (Fin p × Fin 2) ↦ normalizedGaussianWishart z i j) := by
    simp only [normalizedGaussianWishart, Matrix.smul_apply]
    exact hTr.inv.smul (hMat i j)
  simp only [Matrix.det_fin_two]
  exact Complex.continuous_re.measurable.comp (((hNorm 0 0).mul (hNorm 1 1)).sub
    ((hNorm 0 1).mul (hNorm 1 0)))

private theorem normalizedDet_nonneg {p : ℕ} (z : Sample (Fin p × Fin 2)) :
    0 ≤ (normalizedGaussianWishart z).det.re := by
  have h := gaussianProbeMatrix_posSemidef z
  have hg : (normalizedGaussianWishart z).PosSemidef := by
    rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
    exact smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1) h.nonneg
  exact (Complex.nonneg_iff.mp hg.det_nonneg).1

private theorem donor_norm_ae_pos {p : ℕ} (hp : 0 < p) :
    ∀ᵐ z : Sample (Fin p × Fin 2) ∂law (Fin p × Fin 2), 0 < ‖z‖ := by
  let e : (Fin p × Fin 2) ≃ Fin (p * 2) := finProdFinEquiv
  have h := (reindexSample_measurePreserving e).quasiMeasurePreserving.ae
    (gaussianColumnEnergy_ae_pos (show 0 < p * 2 by omega))
  filter_upwards [h] with z hz
  have hSq : 0 < ‖reindexSample e z‖ ^ 2 := by rw [seedRow_norm_sq]; positivity
  rw [LinearIsometryEquiv.norm_map] at hSq
  rcases (norm_nonneg z).eq_or_lt with hz' | hz'
  · simp [← hz'] at hSq
  · exact hz'

private theorem donor_norm_nat_lintegral {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (∫⁻ x : Sample (Fin p × Fin 2), ENNReal.ofReal ((‖x‖ ^ 2) ^ k) ∂law (Fin p × Fin 2)) =
      ENNReal.ofReal ((2 : ℝ) ^ k * ((p * 2).ascFactorial k : ℝ)) := by
  let e : (Fin p × Fin 2) ≃ Fin (p * 2) := finProdFinEquiv
  have hMeas : Measurable (fun x : Sample (Fin (p * 2)) ↦ ENNReal.ofReal ((‖x‖ ^ 2) ^ k)) := by fun_prop
  simpa only [LinearIsometryEquiv.norm_map] using
    ((reindexSample_measurePreserving e).lintegral_comp hMeas).trans
      (rawNorm_nat_lintegral (by omega : 0 < p * 2) k)

/-- The exact integer determinant moments of the original normalized
two-column complex Wishart density. The denominator is the radial
moment at shape twice the donor row count. -/
theorem normalizedWishartDet_nat_lintegral {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∫⁻ z : Sample (Fin (n + 1) × Fin 2),
        ENNReal.ofReal ((normalizedGaussianWishart z).det.re ^ k) ∂law (Fin (n + 1) × Fin 2)) =
      ENNReal.ofReal (((n + 1).ascFactorial k : ℝ) * (n.ascFactorial k : ℝ) /
        (((n + 1) * 2).ascFactorial (2 * k) : ℕ)) := by
  have hp : 0 < n + 1 := by omega
  let f (r : ℝ) := ENNReal.ofReal ((r ^ (2 : ℕ)) ^ (2 * k))
  let A (z : Sample (Fin (n + 1) × Fin 2)) :=
    ENNReal.ofReal ((normalizedGaussianWishart z).det.re ^ k)
  let B (z : Sample (Fin (n + 1)) × Sample (Fin (n + 1))) :=
    ENNReal.ofReal (seedWishartDet z.1 z.2 ^ k)
  have hf : Measurable f := by unfold f; fun_prop
  have hA : Measurable A := (measurable_normalizedDet.pow_const k).ennreal_ofReal
  have hB : Measurable B := ((measurable_seedDet (n + 1)).pow_const k).ennreal_ofReal
  have hFactor := gaussianLaw_radial_angular_lintegral f A hf hA
    (fun r hr z ↦ by simp only [A, normalizedGaussianWishart_real_smul hr.ne'])
  have hEq : (fun z ↦ f ‖z‖ * A z) =ᵐ[law (Fin (n + 1) × Fin 2)]
      fun z ↦ B (twoColumns z) := by
    filter_upwards [donor_norm_ae_pos hp] with z hz
    have hzSq : ‖z‖ ^ 2 ≠ 0 := (pow_pos hz _).ne'
    have hTr : (seedWishartGram (twoColumns z).1 (twoColumns z).2).trace.re ≠ 0 := by
      rwa [seedGram_trace_eq_norm hp]
    have hDet := traceNormalized_det_re hTr
    rw [traceNormalized_seedGram_eq hp, seedGram_trace_eq_norm hp, seedWishartGram_det, Complex.ofReal_re] at hDet
    unfold f A B
    have he : ((‖z‖ ^ 2) ^ 2) ^ k = (‖z‖ ^ 2) ^ (2 * k) := (pow_mul (‖z‖ ^ 2) 2 k).symm
    rw [hDet, mul_pow, he, ENNReal.ofReal_mul (by positivity)]
  have hRad : (∫⁻ z : Sample (Fin (n + 1) × Fin 2), f ‖z‖ ∂law (Fin (n + 1) × Fin 2)) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * k) * (((n + 1) * 2).ascFactorial (2 * k) : ℝ)) :=
    donor_norm_nat_lintegral hp (2 * k)
  rw [lintegral_congr_ae hEq, (twoColumns_measurePreserving _).lintegral_comp hB,
    seedWishartDet_nat_lintegral hn, hRad] at hFactor
  let R : ℝ := (2 : ℝ) ^ (2 * k)
  let X : ℝ := ((n + 1).ascFactorial k : ℝ) * (n.ascFactorial k : ℝ)
  let Y : ℝ := (((n + 1) * 2).ascFactorial (2 * k) : ℕ)
  have hR : 0 < R := by unfold R; positivity
  have hY : 0 < Y := by
    unfold Y
    have hNat (r : ℕ) : 0 < ((n + 1) * 2).ascFactorial r := by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.ascFactorial_succ]; exact Nat.mul_pos (by omega) ih
    exact_mod_cast hNat (2 * k)
  have hX : 0 ≤ X := by unfold X; positivity
  have hFactor' : ENNReal.ofReal (R * X) = ENNReal.ofReal (R * Y) *
      (∫⁻ z, A z ∂law (Fin (n + 1) × Fin 2)) := by
    simpa only [R, X, Y, f, mul_assoc] using hFactor
  rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_mul hR.le, mul_assoc] at hFactor'
  have hDivide := congrArg (fun q : ENNReal ↦ (ENNReal.ofReal R)⁻¹ * q) hFactor'
  simp only [← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hR))
    ENNReal.ofReal_ne_top, one_mul] at hDivide
  change (∫⁻ z, A z ∂law (Fin (n + 1) × Fin 2)) = ENNReal.ofReal (X / Y)
  have hc : ENNReal.ofReal Y ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hY)
  have hcTop : ENNReal.ofReal Y ≠ ∞ := ENNReal.ofReal_ne_top
  have hTarget : ENNReal.ofReal X = ENNReal.ofReal Y * ENNReal.ofReal (X / Y) := by
    rw [← ENNReal.ofReal_mul hY.le]
    congr 1
    field_simp [hY.ne']
  calc
    _ = (ENNReal.ofReal Y)⁻¹ * (ENNReal.ofReal Y *
      (∫⁻ z, A z ∂law (Fin (n + 1) × Fin 2))) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hcTop, one_mul]
    _ = (ENNReal.ofReal Y)⁻¹ * (ENNReal.ofReal Y * ENNReal.ofReal (X / Y)) := by rw [← hDivide, hTarget]
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hcTop, one_mul]


private def weightedEnergy {m p : ℕ} (w : Fin m → ℝ) (x : Fin m → Sample (Fin p)) : ℝ :=
  ∑ i, w i * gaussianColumnEnergy (x i)

private theorem weightedEnergy_nonneg {m p : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin m → Sample (Fin p)) : 0 ≤ weightedEnergy w x := by
  unfold weightedEnergy
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (by unfold gaussianColumnEnergy; positivity)

private theorem weightedEnergy_measurable {m p : ℕ} (w : Fin m → ℝ) :
    Measurable (weightedEnergy (p := p) w) :=
  Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_columnEnergy p).comp (measurable_pi_apply i)).const_mul _

/-- The exact binomial convolution for a weighted sum of independent
unit-rate Gaussian column energies. -/
def weightedGammaMoment (p : ℕ) : {m : ℕ} → (Fin m → ℝ) → ℕ → ℝ
  | 0, _, k => if k = 0 then 1 else 0
  | m + 1, w, k =>
    ∑ j ∈ Finset.range (k + 1), (w 0 ^ j * p.ascFactorial j) *
      weightedGammaMoment p (fun i : Fin m ↦ w i.succ) (k - j) * k.choose j

private theorem weightedGammaMoment_nonneg {m p : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (k : ℕ) : 0 ≤ weightedGammaMoment p w k := by
  induction m generalizing k with
  | zero => cases k <;> norm_num [weightedGammaMoment]
  | succ m ih =>
    rw [weightedGammaMoment]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hw 0) _) (by positivity))
      (ih _ (fun i ↦ hw i.succ) _)) (by positivity)

/-- Under product Gaussian law, the convolution evaluates every
nonnegative integer power of the weighted column energy. -/
theorem weightedEnergy_nat_lintegral {m p : ℕ} (hp : 0 < p) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    (∫⁻ x : Fin m → Sample (Fin p), ENNReal.ofReal (weightedEnergy w x ^ k) ∂gaussianColumnsLaw (Fin m) p) =
      ENNReal.ofReal (weightedGammaMoment p w k) := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [weightedEnergy, weightedGammaMoment]
  | succ m ih =>
    let w' (i : Fin m) := w i.succ
    let μ := gaussianColumnsLaw (Fin m) p
    let ν := law (Fin p)
    let H (x : Sample (Fin p)) := w 0 * gaussianColumnEnergy x
    let L (x : Fin m → Sample (Fin p)) := weightedEnergy w' x
    let Q (z : (Fin m → Sample (Fin p)) × Sample (Fin p)) := ENNReal.ofReal ((H z.2 + L z.1) ^ k)
    have hH : Measurable H := (measurable_columnEnergy p).const_mul _
    have hL : Measurable L := weightedEnergy_measurable w'
    have hQ : Measurable Q := (((hH.comp measurable_snd).add (hL.comp measurable_fst)).pow_const _).ennreal_ofReal
    have hH0 (x : Sample (Fin p)) : 0 ≤ H x :=
      mul_nonneg (hw 0) (by unfold gaussianColumnEnergy; positivity)
    have hL0 (x : Fin m → Sample (Fin p)) : 0 ≤ L x := weightedEnergy_nonneg w' (fun i ↦ hw i.succ) x
    let split := splitFreshSite (A := fun _ : Fin (m + 1) ↦ Sample (Fin p)) 0
    have hSplit : MeasurePreserving split (gaussianColumnsLaw (Fin (m + 1)) p) (μ.prod ν) :=
      splitFreshSite_measurePreserving (fun _ ↦ ν) 0
    have hEnergy (x : Fin (m + 1) → Sample (Fin p)) :
        weightedEnergy w x = H (split x).2 + L (split x).1 := by
      simp only [weightedEnergy, Fin.sum_univ_succ, H, L, w']
      rfl
    simp_rw [hEnergy]
    change (∫⁻ x, Q (split x) ∂gaussianColumnsLaw (Fin (m + 1)) p) = _
    rw [hSplit.lintegral_comp hQ, weightedGammaMoment]
    let D (j : ℕ) (z : (Fin m → Sample (Fin p)) × Sample (Fin p)) :=
      ENNReal.ofReal (L z.1 ^ (k - j)) * ENNReal.ofReal (H z.2 ^ j) * (k.choose j : ℝ≥0∞)
    have hTerm (j : ℕ) (z : (Fin m → Sample (Fin p)) × Sample (Fin p)) :
        ENNReal.ofReal (H z.2 ^ j * L z.1 ^ (k - j) * k.choose j) = D j z := by
      unfold D
      rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (hH0 _) _) (pow_nonneg (hL0 _) _)),
        ENNReal.ofReal_mul (pow_nonneg (hH0 _) _), ENNReal.ofReal_natCast,
        mul_comm (ENNReal.ofReal (H z.2 ^ j))]
    have hPt (z : (Fin m → Sample (Fin p)) × Sample (Fin p)) :
        Q z = ∑ j ∈ Finset.range (k + 1), D j z := by
      unfold Q
      rw [add_pow, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
        mul_nonneg (mul_nonneg (pow_nonneg (hH0 _) _) (pow_nonneg (hL0 _) _)) (by positivity))]
      exact Finset.sum_congr rfl fun j _ ↦ hTerm j z
    simp_rw [hPt]
    have hDM (j : ℕ) : Measurable (D j) := ((((hL.comp measurable_fst).pow_const (k - j)).ennreal_ofReal).mul
      (((hH.comp measurable_snd).pow_const j).ennreal_ofReal)).mul_const _
    rw [lintegral_finsetSum _ (fun j _ ↦ hDM j)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg (hw 0) _) (by positivity))
        (weightedGammaMoment_nonneg w' (fun i ↦ hw i.succ) _)) (by positivity))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hHead : (∫⁻ x, ENNReal.ofReal (H x ^ j) ∂ν) = ENNReal.ofReal (w 0 ^ j * p.ascFactorial j) := by
      simp_rw [H, mul_pow, ENNReal.ofReal_mul (pow_nonneg (hw 0) j)]
      rw [lintegral_const_mul _ ((measurable_columnEnergy p).pow_const _).ennreal_ofReal,
        columnEnergy_nat_lintegral hp j]
    have hTail : (∫⁻ x, ENNReal.ofReal (L x ^ (k - j)) ∂μ) =
        ENNReal.ofReal (weightedGammaMoment p w' (k - j)) :=
      ih w' (fun i ↦ hw i.succ) (k - j)
    unfold D
    rw [lintegral_mul_const _ (by fun_prop)]
    rw [lintegral_prod_mul (hL.pow_const _).ennreal_ofReal.aemeasurable
      (hH.pow_const _).ennreal_ofReal.aemeasurable, hHead, hTail]
    have hW : (0 : ℝ) ≤ w 0 ^ j * (p.ascFactorial j : ℝ) :=
      mul_nonneg (pow_nonneg (hw 0) _) (by positivity)
    have hM := weightedGammaMoment_nonneg (p := p) w' (fun i ↦ hw i.succ) (k - j)
    rw [ENNReal.ofReal_mul (mul_nonneg hW hM), ENNReal.ofReal_mul hW, ENNReal.ofReal_natCast]
    ac_rfl

private def weightedMeanEnergy {I : Type*} [Fintype I] {p : ℕ}
    (w : I → ℝ) (x : I → Sample (Fin p)) : ℝ :=
  ∑ i, w i * gaussianColumnEnergy (x i)

private theorem weightedMeanEnergy_measurable {I : Type*} [Fintype I] {p : ℕ}
    (w : I → ℝ) : Measurable (weightedMeanEnergy (p := p) w) :=
  Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_columnEnergy p).comp (measurable_pi_apply i)).const_mul _

/-- Conditional positive moments for every fixed donor density diagonalized
by `U`. The conditional problem is exactly a finite weighted Gamma sum. -/
theorem gaussianProbeTrace_diagonal_nat_lintegral {I : Type*} [Fintype I] [DecidableEq I]
    {m p : ℕ} (hp : 0 < p) (e : Fin m ≃ I)
    (ρ : Matrix I I ℂ) (U : Matrix.unitaryGroup I ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hDiag : (U : Matrix I I ℂ)ᴴ * ρ * (U : Matrix I I ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)))
    (k : ℕ) :
    (∫⁻ x : Sample (Fin p × I), ENNReal.ofReal (gaussianProbeTrace ρ x ^ k) ∂law (Fin p × I)) =
      ENNReal.ofReal (weightedGammaMoment p (w ∘ e) k / (p : ℝ) ^ k) := by
  let G (x : I → Sample (Fin p)) := ENNReal.ofReal ((weightedMeanEnergy w x / p) ^ k)
  have hG : Measurable G := ((weightedMeanEnergy_measurable w).div_const _ |>.pow_const _).ennreal_ofReal
  have hPt (x : Sample (Fin p × I)) : gaussianProbeTrace ρ x =
      weightedMeanEnergy w (gaussianArrayColumns (gaussianRotateRows p U x)) / p := by
    rw [← gaussianProbeTrace_conjugate U ρ x, hDiag, gaussianProbeTrace_diagonal]
    unfold weightedMeanEnergy gaussianDiagonalProbe gaussianColumnMean
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
  simp_rw [hPt]
  change (∫⁻ x, G (gaussianArrayColumns (gaussianRotateRows p U x)) ∂law (Fin p × I)) = _
  have hMP : MeasurePreserving (fun x : Sample (Fin p × I) ↦ gaussianArrayColumns (gaussianRotateRows p U x))
      (law (Fin p × I)) (gaussianColumnsLaw I p) :=
    (gaussianArrayColumns_measurePreserving p).comp (gaussianRotateRows_measurePreserving p U)
  rw [hMP.lintegral_comp hG]
  let c := MeasurableEquiv.piCongrLeft (fun _ : I ↦ Sample (Fin p)) e
  have hC : MeasurePreserving c (gaussianColumnsLaw (Fin m) p) (gaussianColumnsLaw I p) :=
    measurePreserving_piCongrLeft (fun _ : I ↦ law (Fin p)) e
  rw [← hC.lintegral_comp hG]
  have hSum (x : Fin m → Sample (Fin p)) : weightedMeanEnergy w (c x) = weightedEnergy (w ∘ e) x := by
    unfold weightedMeanEnergy weightedEnergy
    symm
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    simp [c, MeasurableEquiv.piCongrLeft]
  have hp' : 0 ≤ (p : ℝ) := by positivity
  have hDiv (x : Fin m → Sample (Fin p)) :
      G (c x) = ENNReal.ofReal (((p : ℝ) ^ k)⁻¹) * ENNReal.ofReal (weightedEnergy (w ∘ e) x ^ k) := by
    unfold G
    rw [hSum, div_pow, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hDiv]
  rw [lintegral_const_mul _ ((weightedEnergy_measurable (w ∘ e)).pow_const _).ennreal_ofReal,
    weightedEnergy_nat_lintegral hp (w ∘ e) (fun i ↦ hw (e i)) k,
    ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- The angular factor of the recipient's normalized Gaussian covariance. -/
def recipientAngle {I : Type*} [Fintype I] [DecidableEq I] {a : ℕ}
    (ρ : Matrix I I ℂ) (x : Sample (Fin a × I)) : ℝ :=
  (Fintype.card I : ℝ) * gaussianWishartNormalizedProbe ρ x

private theorem recipientTrace_ae_pos {I : Type*} [Fintype I] [Nonempty I] {a : ℕ} (ha : 0 < a) :
    ∀ᵐ x : Sample (Fin a × I) ∂law (Fin a × I), 0 < (gaussianProbeMatrix x).trace.re := by
  let i₀ : I := Classical.choice ‹Nonempty I›
  have hP := (measurePreserving_eval (fun _ : I ↦ law (Fin a)) i₀).comp
    (gaussianArrayColumns_measurePreserving a)
  have hX := hP.quasiMeasurePreserving.ae (gaussianColumnEnergy_ae_pos ha)
  filter_upwards [hX] with x hx
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, gaussianProbeMatrix_re_diag]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · unfold gaussianColumnMean gaussianColumnEnergy
    positivity
  · exact div_pos hx (by exact_mod_cast ha)

private theorem recipientAngle_eq_trace_norm {I : Type*} [Fintype I] [DecidableEq I]
    {a : ℕ} (ρ : Matrix I I ℂ) (x : Sample (Fin a × I)) :
    recipientAngle ρ x = (Fintype.card I : ℝ) * (ρ * normalizedGaussianWishart x).trace.re := by
  unfold recipientAngle gaussianWishartNormalizedProbe gaussianProbeTrace normalizedGaussianWishart
  rw [Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, div_eq_inv_mul]

private theorem recipientAngle_measurable {I : Type*} [Fintype I] [DecidableEq I]
    {a : ℕ} (ρ : Matrix I I ℂ) : Measurable (recipientAngle (a := a) ρ) :=
  ((measurable_gaussianProbeTrace ρ).div (measurable_gaussianProbeTrace 1)).const_mul _

private theorem recipientAngle_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {a : ℕ} (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (x : Sample (Fin a × I)) : 0 ≤ recipientAngle ρ x := by
  unfold recipientAngle gaussianWishartNormalizedProbe gaussianProbeTrace
  rw [Matrix.one_mul]
  have hx := gaussianProbeMatrix_posSemidef x
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg hx)).1 (Complex.nonneg_iff.mp hx.trace_nonneg).1)

/-- Separating the actual retained recipient radius works for any fixed
positive donated density, including products of independent gifts. -/
theorem recipientProbe_radial_angle_lintegral {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℕ} (ha : 0 < a) (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (s : ℝ) :
    (∫⁻ x : Sample (Fin a × I), ENNReal.ofReal (gaussianProbeTrace ρ x ^ s) ∂law (Fin a × I)) =
      (∫⁻ x : Sample (Fin a × I), ENNReal.ofReal (gaussianWishartRadial x ^ s) ∂law (Fin a × I)) *
        ∫⁻ x : Sample (Fin a × I), ENNReal.ofReal (recipientAngle ρ x ^ s) ∂law (Fin a × I) := by
  let _ : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  let W (x : Sample (Fin a × I)) := ENNReal.ofReal (recipientAngle ρ x ^ s)
  let R (r : ℝ) := ENNReal.ofReal ((r ^ 2 / (2 * a * Fintype.card I)) ^ s)
  have hW : Measurable W := ((recipientAngle_measurable ρ).pow_const _).ennreal_ofReal
  have hR : Measurable R := ((measurable_id'.pow_const (2 : ℕ)).div_const _ |>.pow_const s).ennreal_ofReal
  have hScale (r : ℝ) (hr : 0 < r) (x : Sample (Fin a × I)) : W (r • x) = W x := by
    unfold W
    rw [recipientAngle_eq_trace_norm, recipientAngle_eq_trace_norm, normalizedGaussianWishart_real_smul hr.ne']
  have hF := gaussianLaw_radial_angular_lintegral R W hR hW hScale
  simp only [R, ← gaussianWishartRadial_eq_norm_sq] at hF
  rw [← hF]
  apply lintegral_congr_ae
  filter_upwards [recipientTrace_ae_pos (I := I) ha] with x hx
  have hr : 0 ≤ gaussianWishartRadial x := div_nonneg hx.le (by positivity)
  unfold W
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr _), ← Real.mul_rpow hr (recipientAngle_nonneg ρ hρ x)]
  congr 2
  unfold recipientAngle gaussianWishartRadial gaussianWishartNormalizedProbe
  have hId : gaussianProbeTrace (1 : Matrix I I ℂ) x = (gaussianProbeMatrix x).trace.re := by
    simp only [gaussianProbeTrace, Matrix.one_mul]
  rw [hId]
  field_simp [hx.ne', show (Fintype.card I : ℝ) ≠ 0 by exact_mod_cast Fintype.card_pos.ne']


open scoped PowerSeries

private def gammaSeries (p : ℕ) (w : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.rescale (-w) (PowerSeries.binomialSeries ℝ (-(p : ℝ)))

private theorem coeff_gammaSeries {p : ℕ} (hp : 0 < p) (w : ℝ) (k : ℕ) :
    PowerSeries.coeff k (gammaSeries p w) = w ^ k * (p.ascFactorial k : ℝ) / k.factorial := by
  have hk : 1 ≤ p + k := by omega
  have hchoose : (p : ℝ) + k - 1 = ((p + k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
  have hAsc : p.ascFactorial k = k.factorial * (p + k - 1).choose k := by
    have he : p = p - 1 + 1 := by omega
    conv_lhs => rw [he, Nat.ascFactorial_eq_factorial_mul_choose]
    congr 2
    omega
  unfold gammaSeries
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    hchoose, Ring.choose_natCast, hAsc, Nat.cast_mul, neg_pow]
  have hFac : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hFac]
  have hsign : (-1 : ℝ) ^ (k * 2) = 1 := by rw [Nat.mul_comm, pow_mul]; norm_num
  ring_nf
  rw [hsign, mul_one]

private theorem gammaSeries_mul_factor (p : ℕ) (w : ℝ) :
    gammaSeries p w * (1 - PowerSeries.C w * PowerSeries.X) ^ p = 1 := by
  have h : PowerSeries.rescale (-w) (PowerSeries.binomialSeries ℝ (p : ℝ)) =
      (1 - PowerSeries.C w * PowerSeries.X) ^ p := by
    rw [PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, PowerSeries.rescale_X,
      map_neg, neg_mul, sub_eq_add_neg]
  rw [← h, gammaSeries, ← map_mul, ← PowerSeries.binomialSeries_add, neg_add_cancel,
    PowerSeries.binomialSeries_zero, map_one]

private def weightedSeries (p : ℕ) {m : ℕ} (w : Fin m → ℝ) : ℝ⟦X⟧ :=
  ∏ i, gammaSeries p (w i)

/-- The exponential generating series packages the exact finite
conditional Gamma moments. -/
theorem weightedGammaMoment_eq_coeff {p m : ℕ} (hp : 0 < p) (w : Fin m → ℝ) (k : ℕ) :
    PowerSeries.coeff k (weightedSeries p w) = weightedGammaMoment p w k / k.factorial := by
  induction m generalizing k with
  | zero => cases k <;> simp [weightedSeries, weightedGammaMoment, PowerSeries.coeff_one]
  | succ m ih =>
    rw [weightedSeries, Fin.prod_univ_succ, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l ↦ PowerSeries.coeff j (gammaSeries p (w 0)) *
        PowerSeries.coeff l (∏ i : Fin m, gammaSeries p (w i.succ))),
      weightedGammaMoment, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hFac : ((k.choose j : ℕ) : ℝ) * j.factorial * (k - j).factorial = k.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
    have hF₁ : (j.factorial : ℝ) ≠ 0 := by positivity
    have hF₂ : ((k - j).factorial : ℝ) ≠ 0 := by positivity
    have hF : (k.factorial : ℝ) ≠ 0 := by positivity
    change PowerSeries.coeff j (gammaSeries p (w 0)) *
      PowerSeries.coeff (k - j) (weightedSeries p (fun i : Fin m ↦ w i.succ)) = _
    rw [coeff_gammaSeries hp, ih]
    field_simp [hF₁, hF₂, hF]
    rw [← hFac]
    ring

/-- The denominator for the four retained weights. Its only inputs are
the determinants of the two trace-one donor densities. -/
def twoGiftDenominator (s t : ℝ) : ℝ⟦X⟧ :=
  1 - PowerSeries.X + PowerSeries.C (s + t - 2 * s * t) * PowerSeries.X ^ 2 -
    PowerSeries.C (s * t) * PowerSeries.X ^ 3 + PowerSeries.C (s ^ 2 * t ^ 2) * PowerSeries.X ^ 4

private def twoGiftWeights (u v : Fin 2 → ℝ) (i : Fin 4) : ℝ :=
  let j := (finProdFinEquiv : (Fin 2 × Fin 2) ≃ Fin 4).symm i
  u j.1 * v j.2

private theorem twoGiftDenominator_factor (u v : Fin 2 → ℝ)
    (hu : u 0 + u 1 = 1) (hv : v 0 + v 1 = 1) :
    (∏ j : Fin 4, (1 - PowerSeries.C (twoGiftWeights u v j) * PowerSeries.X)) =
      twoGiftDenominator (u 0 * u 1) (v 0 * v 1) := by
  rw [← Fintype.prod_equiv (finProdFinEquiv : (Fin 2 × Fin 2) ≃ Fin 4)
    (fun j ↦ 1 - PowerSeries.C (u j.1 * v j.2) * PowerSeries.X) _ (by simp [twoGiftWeights])]
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]
  have hu' : u 1 = 1 - u 0 := by linarith
  have hv' : v 1 = 1 - v 0 := by linarith
  unfold twoGiftDenominator
  simp only [hu', hv', map_mul, map_sub, map_one, map_add, map_ofNat, map_pow]
  ring

/-- The exact conditional generating series of the tensor-product
spectrum is determined by the two independent donor determinants. -/
theorem twoGiftSeries_mul_denominator (p : ℕ) (u v : Fin 2 → ℝ)
    (hu : u 0 + u 1 = 1) (hv : v 0 + v 1 = 1) :
    weightedSeries p (twoGiftWeights u v) * (twoGiftDenominator (u 0 * u 1) (v 0 * v 1)) ^ p = 1 := by
  rw [← twoGiftDenominator_factor u v hu hv, ← Finset.prod_pow, weightedSeries, ← Finset.prod_mul_distrib]
  simp only [gammaSeries_mul_factor, Finset.prod_const_one]

private theorem constantCoeff_twoGiftDenominator (s t : ℝ) :
    PowerSeries.constantCoeff (twoGiftDenominator s t) = 1 := by
  simp [twoGiftDenominator, map_add, map_sub, map_mul, map_pow]

/-- The donor spectra enter all recipient moments only through their two
determinants. This identity is exact before donor averaging. -/
theorem twoGift_weightedGammaMoment_eq_determinant_coeff {p : ℕ} (hp : 0 < p)
    (u v : Fin 2 → ℝ) (hu : u 0 + u 1 = 1) (hv : v 0 + v 1 = 1) (k : ℕ) :
    weightedGammaMoment p (twoGiftWeights u v) k =
      PowerSeries.coeff k (((twoGiftDenominator (u 0 * u 1) (v 0 * v 1)) ^ p).invOfUnit 1) * k.factorial := by
  let q := (twoGiftDenominator (u 0 * u 1) (v 0 * v 1)) ^ p
  have hq : PowerSeries.constantCoeff q = (↑(1 : ℝˣ) : ℝ) := by
    simp [q, constantCoeff_twoGiftDenominator, map_pow]
  have h := twoGiftSeries_mul_denominator p u v hu hv
  have hEq : weightedSeries p (twoGiftWeights u v) = q.invOfUnit 1 := by
    calc
      _ = weightedSeries p (twoGiftWeights u v) * (q * q.invOfUnit 1) := by
        rw [PowerSeries.mul_invOfUnit q 1 hq, mul_one]
      _ = _ := by rw [← mul_assoc, h, one_mul]
  have hCoeff := congrArg (PowerSeries.coeff k) hEq
  rw [weightedGammaMoment_eq_coeff hp] at hCoeff
  exact (div_eq_iff (by positivity)).mp hCoeff


private def twoGiftCoefficient (a k : ℕ) (s t : ℝ) : ℝ :=
  PowerSeries.coeff k (((twoGiftDenominator s t) ^ a).invOfUnit 1)

private theorem twoGiftCoefficient_zero (a : ℕ) (s t : ℝ) :
    twoGiftCoefficient a 0 s t = 1 := by
  simp [twoGiftCoefficient, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]

private theorem twoGiftSeries_diffEq {a : ℕ} (ha : 0 < a) (s t : ℝ) :
    let P := twoGiftDenominator s t
    let C := (P ^ a).invOfUnit 1
    P * PowerSeries.derivative C = -((a : ℝ⟦X⟧) * PowerSeries.derivative P * C) := by
  dsimp
  let P := twoGiftDenominator s t
  let C := (P ^ a).invOfUnit 1
  have hP : PowerSeries.constantCoeff (P ^ a) = ↑(1 : ℝˣ) := by
    simp [P, map_pow, constantCoeff_twoGiftDenominator]
  have hMul : P ^ a * C = 1 := PowerSeries.mul_invOfUnit _ _ hP
  have hCancel : C * P ^ a = 1 := PowerSeries.invOfUnit_mul _ _ hP
  have hD := congrArg PowerSeries.derivative hMul
  rw [Derivation.leibniz, PowerSeries.derivative_one, PowerSeries.derivative_pow, smul_eq_mul, smul_eq_mul] at hD
  have hPow : P * P ^ (a - 1) = P ^ a := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hD' : P ^ a * (P * PowerSeries.derivative C + (a : ℝ⟦X⟧) * PowerSeries.derivative P * C) = 0 := by
    calc
      _ = P * (P ^ a * PowerSeries.derivative C +
          C * ((a : ℝ⟦X⟧) * P ^ (a - 1) * PowerSeries.derivative P)) := by
        rw [← hPow]
        ring
      _ = _ := by rw [hD, mul_zero]
  have hFinal : P * PowerSeries.derivative C + (a : ℝ⟦X⟧) * PowerSeries.derivative P * C = 0 := by
    calc
      _ = C * (P ^ a * (P * PowerSeries.derivative C +
          (a : ℝ⟦X⟧) * PowerSeries.derivative P * C)) := by rw [← mul_assoc, hCancel, one_mul]
      _ = _ := by rw [hD', mul_zero]
  change P * PowerSeries.derivative C = _
  calc
    _ = P * PowerSeries.derivative C + (a : ℝ⟦X⟧) * PowerSeries.derivative P * C -
        (a : ℝ⟦X⟧) * PowerSeries.derivative P * C := by ring
    _ = _ := by rw [hFinal, zero_sub]

private theorem coeff_monomial_mul (c : ℝ) (j k : ℕ) (F : ℝ⟦X⟧) :
    PowerSeries.coeff k ((PowerSeries.C c * PowerSeries.X ^ j) * F) =
      if j ≤ k then c * PowerSeries.coeff (k - j) F else 0 := by
  rw [show (PowerSeries.C c * PowerSeries.X ^ j) * F =
      (PowerSeries.C c * F) * PowerSeries.X ^ j by ring,
    PowerSeries.coeff_mul_X_pow']
  split
  · rw [PowerSeries.coeff_C_mul]
  · rfl

private theorem derivative_monomial (c : ℝ) (j : ℕ) :
    PowerSeries.derivative (PowerSeries.C c * PowerSeries.X ^ j : ℝ⟦X⟧) =
      PowerSeries.C (c * j) * PowerSeries.X ^ (j - 1) := by
  rw [Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_pow, PowerSeries.derivative_X]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, map_mul]
  rw [map_natCast, mul_assoc]

private theorem coeff_mul_denominator (s t : ℝ) (k : ℕ) (F : ℝ⟦X⟧) :
    PowerSeries.coeff k (twoGiftDenominator s t * F) =
      PowerSeries.coeff k F -
      (if 1 ≤ k then PowerSeries.coeff (k - 1) F else 0) +
      (if 2 ≤ k then (s + t - 2 * s * t) * PowerSeries.coeff (k - 2) F else 0) -
      (if 3 ≤ k then (s * t) * PowerSeries.coeff (k - 3) F else 0) +
      (if 4 ≤ k then (s ^ 2 * t ^ 2) * PowerSeries.coeff (k - 4) F else 0) := by
  unfold twoGiftDenominator
  have hX : PowerSeries.coeff k (PowerSeries.X * F) =
      if 1 ≤ k then PowerSeries.coeff (k - 1) F else 0 := by
    simpa only [map_one, one_mul, pow_one] using coeff_monomial_mul 1 1 k F
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, hX, coeff_monomial_mul]
  by_cases h : 2 ≤ k
  · simp only [h, ite_true]
  · simp only [h, ite_false, zero_add, sub_zero]

private theorem denominator_derivative (s t : ℝ) :
    PowerSeries.derivative (twoGiftDenominator s t) =
      -1 + PowerSeries.C (2 * (s + t - 2 * s * t)) * PowerSeries.X -
      PowerSeries.C (3 * (s * t)) * PowerSeries.X ^ 2 +
      PowerSeries.C (4 * (s ^ 2 * t ^ 2)) * PowerSeries.X ^ 3 := by
  simp only [twoGiftDenominator, map_add, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
    derivative_monomial, zero_sub]
  have htwo : PowerSeries.derivative (2 : ℝ⟦X⟧) = 0 := by
    rw [show (2 : ℝ⟦X⟧) = 1 + 1 by norm_num, map_add, PowerSeries.derivative_one, zero_add]
  norm_num [map_mul, map_ofNat, htwo]
  ring

private theorem coeff_mul_derivative_denominator (s t : ℝ) (k : ℕ) (F : ℝ⟦X⟧) :
    PowerSeries.coeff k (PowerSeries.derivative (twoGiftDenominator s t) * F) =
      -PowerSeries.coeff k F +
      (if 1 ≤ k then (2 * (s + t - 2 * s * t)) * PowerSeries.coeff (k - 1) F else 0) -
      (if 2 ≤ k then (3 * (s * t)) * PowerSeries.coeff (k - 2) F else 0) +
      (if 3 ≤ k then (4 * (s ^ 2 * t ^ 2)) * PowerSeries.coeff (k - 3) F else 0) := by
  rw [denominator_derivative]
  have hX : PowerSeries.coeff k ((PowerSeries.C (2 * (s + t - 2 * s * t)) * PowerSeries.X) * F) =
      if 1 ≤ k then (2 * (s + t - 2 * s * t)) * PowerSeries.coeff (k - 1) F else 0 := by
    simpa only [pow_one] using coeff_monomial_mul (2 * (s + t - 2 * s * t)) 1 k F
  simp only [add_mul, sub_mul, neg_mul, one_mul, map_add, map_sub, map_neg, hX, coeff_monomial_mul]

/-- The sparse real coefficient recurrence yields the finite angular
moments without enumerating permutations or selecting eigenvectors
measurably. -/
theorem twoGiftCoefficient_succ {a : ℕ} (ha : 0 < a) (k : ℕ) (s t : ℝ) :
    twoGiftCoefficient a (k + 1) s t =
      (((k + a : ℕ) : ℝ) * twoGiftCoefficient a k s t -
        (if 1 ≤ k then ((k - 1 + 2 * a : ℕ) : ℝ) * (s + t - 2 * s * t) *
          twoGiftCoefficient a (k - 1) s t else 0) +
        (if 2 ≤ k then ((k - 2 + 3 * a : ℕ) : ℝ) * (s * t) *
          twoGiftCoefficient a (k - 2) s t else 0) -
        (if 3 ≤ k then ((k - 3 + 4 * a : ℕ) : ℝ) * (s ^ 2 * t ^ 2) *
          twoGiftCoefficient a (k - 3) s t else 0)) / (k + 1 : ℝ) := by
  let F := ((twoGiftDenominator s t) ^ a).invOfUnit 1
  have h := congrArg (PowerSeries.coeff k) (twoGiftSeries_diffEq ha s t)
  change PowerSeries.coeff k (twoGiftDenominator s t * PowerSeries.derivative F) =
    PowerSeries.coeff k (-((a : ℝ⟦X⟧) * PowerSeries.derivative (twoGiftDenominator s t) * F)) at h
  have hCast : (a : ℝ⟦X⟧) = PowerSeries.C (a : ℝ) := (map_natCast PowerSeries.C a).symm
  rw [map_neg, mul_assoc, hCast,
    PowerSeries.coeff_C_mul, coeff_mul_denominator, coeff_mul_derivative_denominator] at h
  simp only [PowerSeries.coeff_derivative] at h
  unfold twoGiftCoefficient
  change PowerSeries.coeff (k + 1) F = _
  have hk : 0 < (k : ℝ) + 1 := by positivity
  apply (eq_div_iff hk.ne').mpr
  by_cases h4 : 4 ≤ k
  · have h1 : 1 ≤ k := by omega
    have h2 : 2 ≤ k := by omega
    have h3 : 3 ≤ k := by omega
    have he1 : k - 1 + 1 = k := by omega
    have he2 : k - 2 + 1 = k - 1 := by omega
    have he3 : k - 3 + 1 = k - 2 := by omega
    have he4 : k - 4 + 1 = k - 3 := by omega
    simp only [h1, h2, h3, h4, ite_true, he1, he2, he3, he4] at h ⊢
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4] at h ⊢
    linear_combination h
  · have hF0 : PowerSeries.constantCoeff F = 1 := by
      unfold F
      simp [PowerSeries.constantCoeff_invOfUnit]
    interval_cases k <;> norm_num [hF0] at h ⊢ <;> linear_combination h


open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff radialMajorantQ)

private theorem normalizedWishart_psd {p : ℕ} (z : Sample (Fin p × Fin 2)) :
    (normalizedGaussianWishart z).PosSemidef := by
  have h := gaussianProbeMatrix_posSemidef z
  rw [normalizedGaussianWishart, ← Matrix.nonneg_iff_posSemidef]
  exact smul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1) h.nonneg

private theorem normalizedWishart_trace_one_ae {p : ℕ} (hp : 0 < p) :
    ∀ᵐ z : Sample (Fin p × Fin 2) ∂law (Fin p × Fin 2), (normalizedGaussianWishart z).trace = 1 := by
  filter_upwards [recipientTrace_ae_pos (I := Fin 2) hp] with z hz
  have hIm := (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef z).trace_nonneg).2
  rw [normalizedGaussianWishart, Matrix.trace_smul]
  apply Complex.ext
  · rw [Complex.real_smul, Complex.re_ofReal_mul, inv_mul_cancel₀ hz.ne', Complex.one_re]
  · rw [Complex.real_smul, Complex.im_ofReal_mul, ← hIm, mul_zero, Complex.one_im]

open scoped Kronecker

private def tensorUnitary (U V : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  ⟨U.val ⊗ₖ V.val, Matrix.kronecker_mem_unitary U.property V.property⟩

private theorem kronecker_diagonalize (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let U := tensorUnitary hA.eigenvectorUnitary hB.eigenvectorUnitary
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ * (A ⊗ₖ B) * U.val =
      Matrix.diagonal (fun i : Fin 2 × Fin 2 ↦ ((hA.eigenvalues i.1 * hB.eigenvalues i.2 : ℝ) : ℂ)) := by
  have hdA := hA.conjStarAlgAut_star_eigenvectorUnitary
  have hdB := hB.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at hdA hdB
  dsimp only [tensorUnitary]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hdA, hdB]
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [hi, hj, ← Complex.ofReal_mul]

/-- For fixed trace-one donors, the native four-column angular moments
are exact coefficients of the determinant-based generating function. -/
theorem twoGift_conditional_angular_nat_lintegral {a : ℕ} (ha : 0 < a)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htA : A.trace = 1) (htB : B.trace = 1) (k : ℕ) :
    0 ≤ twoGiftCoefficient a k A.det.re B.det.re ∧
    (∫⁻ x : Sample (Fin a × (Fin 2 × Fin 2)),
      ENNReal.ofReal (recipientAngle (A ⊗ₖ B) x ^ k) ∂law (Fin a × (Fin 2 × Fin 2))) =
      ENNReal.ofReal ((4 : ℝ) ^ k * k.factorial * twoGiftCoefficient a k A.det.re B.det.re /
        ((a * 4).ascFactorial k : ℕ)) := by
  let u := hA.isHermitian.eigenvalues
  let v := hB.isHermitian.eigenvalues
  let U := tensorUnitary hA.isHermitian.eigenvectorUnitary hB.isHermitian.eigenvectorUnitary
  have hu : u 0 + u 1 = 1 := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    simpa [htA, Fin.sum_univ_two, Complex.add_re, u] using h.symm
  have hv : v 0 + v 1 = 1 := by
    have h := congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
    simpa [htB, Fin.sum_univ_two, Complex.add_re, v] using h.symm
  have hdA : A.det.re = u 0 * u 1 := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    simp [u, Complex.mul_re]
  have hdB : B.det.re = v 0 * v 1 := by
    rw [hB.isHermitian.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    simp [v, Complex.mul_re]
  have hWeights : ∀ i : Fin 2 × Fin 2, 0 ≤ u i.1 * v i.2 :=
    fun i ↦ mul_nonneg (hA.eigenvalues_nonneg i.1) (hB.eigenvalues_nonneg i.2)
  have hRaw := gaussianProbeTrace_diagonal_nat_lintegral ha
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm (A ⊗ₖ B) U
    (fun i ↦ u i.1 * v i.2) hWeights (kronecker_diagonalize A B hA.isHermitian hB.isHermitian) k
  have hDetMom := twoGift_weightedGammaMoment_eq_determinant_coeff ha u v hu hv k
  have hW0 := weightedGammaMoment_nonneg (p := a) (twoGiftWeights u v)
    (fun i ↦ hWeights ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i)) k
  rw [hDetMom, ← hdA, ← hdB] at hW0
  refine ⟨nonneg_of_mul_nonneg_left hW0 (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < k.factorial), ?_⟩
  change _ = ENNReal.ofReal (weightedGammaMoment a (twoGiftWeights u v) k / (a : ℝ) ^ k) at hRaw
  rw [hDetMom, ← hdA, ← hdB] at hRaw
  have hFactor := recipientProbe_radial_angle_lintegral ha (A ⊗ₖ B) (hA.kronecker hB) (k : ℝ)
  simp only [Real.rpow_natCast] at hFactor
  let F := twoGiftCoefficient a k A.det.re B.det.re
  let L : ℝ := ((a * 4).ascFactorial k : ℕ)
  let R : ℝ := L / ((a * 4 : ℕ) : ℝ) ^ k
  have ha₄ : 0 < a * Fintype.card (Fin 2 × Fin 2) := by simp; omega
  have ha₄' : 0 < ((a * Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) + (k : ℝ) := by positivity
  have hRadius :
      (∫⁻ x : Sample (Fin a × (Fin 2 × Fin 2)), ENNReal.ofReal (gaussianWishartRadial x ^ k)
        ∂law (Fin a × (Fin 2 × Fin 2))) = ENNReal.ofReal R := by
    have hG := wishartGammaRatio_eq_ascFactorial (p := a) (D := 4) (by omega) k
    have hRad := gaussianWishartRadial_rpow_lintegral
      (I := Fin 2 × Fin 2) (s := (k : ℝ)) ha₄ ha₄'
    simp only [Real.rpow_natCast] at hRad
    rw [hRad]
    simp only [Fintype.card_prod, Fintype.card_fin, show 2 * 2 = 4 by decide]
    simp only [wishartGammaRatio] at hG
    rw [hG, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_eq_div]
  rw [hRadius] at hFactor
  rw [hRaw] at hFactor
  change ENNReal.ofReal (F * k.factorial / (a : ℝ) ^ k) = _ at hFactor
  have hL : 0 < L := by
    unfold L
    have hEq : a * 4 - 1 + 1 = a * 4 := by omega
    have hP := Nat.ascFactorial_pos (a * 4 - 1) k
    rw [hEq] at hP
    exact_mod_cast hP
  have hR : 0 < R := by unfold R; positivity
  have hExpected : ENNReal.ofReal (F * k.factorial / (a : ℝ) ^ k) =
      ENNReal.ofReal R * ENNReal.ofReal ((4 : ℝ) ^ k * k.factorial * F / L) := by
    rw [← ENNReal.ofReal_mul hR.le]
    congr 1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    unfold R
    push_cast
    rw [mul_pow]
    field_simp [haR.ne', hL.ne']
  rw [hExpected] at hFactor
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top).mp hFactor.symm

private def determinantMoment (n k : ℕ) : ℚ :=
  (((n + 1).ascFactorial k * n.ascFactorial k : ℕ) : ℚ) /
    ((((n + 1) * 2).ascFactorial (2 * k) : ℕ) : ℚ)

private def donorMomentStep {R : Type*} [Field R] (p : ℕ) (older : ℕ → ℕ → ℕ → R)
    (k r t : ℕ) : R :=
  (((k - 1 + p : ℕ) : R) * older (k - 1) r t -
      (if 2 ≤ k then ((k - 2 + 2 * p : ℕ) : R) *
        (older (k - 2) (r + 1) t + older (k - 2) r (t + 1) - 2 * older (k - 2) (r + 1) (t + 1))
      else 0) +
      (if 3 ≤ k then ((k - 3 + 3 * p : ℕ) : R) * older (k - 3) (r + 1) (t + 1) else 0) -
      (if 4 ≤ k then ((k - 4 + 4 * p : ℕ) : R) * older (k - 4) (r + 2) (t + 2) else 0)) / (k : R)

private def momentGrid (limit : ℕ) (f : ℕ → ℕ → ℚ) : Array (Array ℚ) :=
  Array.ofFn (fun r : Fin (limit + 1) ↦ Array.ofFn (fun s : Fin (limit + 1) ↦ f r s))

def readTable (rows : Array (Array (Array ℚ))) (k r s : ℕ) : ℚ :=
  ((rows[k]?.getD #[])[r]?.getD #[])[s]?.getD 0

def donorMomentTable (p n limit : ℕ) : ℕ → Array (Array (Array ℚ))
  | 0 => #[momentGrid limit (fun r s ↦ determinantMoment n r * determinantMoment n s)]
  | k + 1 =>
    let rows := donorMomentTable p n limit k
    rows.push (momentGrid (limit - (k + 1)) (donorMomentStep p (readTable rows) (k + 1)))

private def twiceGiftMoment (k : ℕ) : ℚ :=
  ((4 ^ k * k.factorial : ℕ) : ℚ) / ((196 : ℕ).ascFactorial k : ℚ) *
    readTable (donorMomentTable 49 6 24 24) k 0 0

private def twiceGiftShiftedMoment (k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun j ↦ (k.choose j : ℚ) * (-20 / 21) ^ j * twiceGiftMoment j).sum

private def twiceGiftBeta (k : ℕ) : ℚ :=
  ((196 - 1).descFactorial k : ℚ) / ((4 ^ k * (49 - 1).descFactorial k : ℕ) : ℚ)

private def twiceGiftAngularUpper : ℚ :=
  let P := ((List.range 12).map fun j ↦ inverseTaylorCoeff (8 / 3) j * twiceGiftShiftedMoment j).sum
  let M := twiceGiftShiftedMoment 24
  let T := fun k ↦ (21 / 20 : ℚ) ^ k * EightDimerCertificate.sqrtUpper (M * twiceGiftBeta (2 * k))
  P + 1701 / 1000 * (T 3 + 12 * T 2 + 78 * T 1)

set_option maxHeartbeats 0 in
/-- The cubed rational two-gift singleton arithmetic, with the exact
original rounded endpoint. -/
theorem twiceGift_numeric_check :
    radialMajorantQ 196 * twiceGiftAngularUpper ^ 3 / (21 / 20 : ℚ) ^ 8 ≤
      checkerboardSevenInverseEndpoint (.inl 0) 2 ^ 3 := by
  decide +kernel


private theorem donorMomentTable_size (p n limit h : ℕ) :
    (donorMomentTable p n limit h).size = h + 1 := by
  induction h with
  | zero => simp [donorMomentTable]
  | succ h ih => simp [donorMomentTable, ih]

private theorem readTable_prefix (p n limit h k r s : ℕ) (hk : k ≤ h) :
    readTable (donorMomentTable p n limit h) k r s =
      readTable (donorMomentTable p n limit k) k r s := by
  induction h with
  | zero =>
    have h0 : k = 0 := by omega
    subst k
    rfl
  | succ h ih =>
    by_cases hh : k = h + 1
    · subst k
      rfl
    · have hk' : k ≤ h := by omega
      have hOld : k ≠ (donorMomentTable p n limit h).size := by
        rw [donorMomentTable_size]
        omega
      rw [donorMomentTable, readTable, Array.getElem?_push, ite_eq_right hOld]
      exact ih hk'

private theorem readTable_zero {p n limit h r s : ℕ} (hr : r ≤ limit) (hs : s ≤ limit) :
    readTable (donorMomentTable p n limit h) 0 r s =
      determinantMoment n r * determinantMoment n s := by
  rw [readTable_prefix p n limit h 0 r s (Nat.zero_le _)]
  have hA : (#[momentGrid limit (fun i j ↦ determinantMoment n i * determinantMoment n j)])[0]? =
      some (momentGrid limit (fun i j ↦ determinantMoment n i * determinantMoment n j)) := by rfl
  rw [readTable, donorMomentTable, hA, Option.getD_some, momentGrid, Array.getElem?_ofFn,
    dite_eq_left (Nat.lt_succ_of_le hr), Option.getD_some, Array.getElem?_ofFn,
    dite_eq_left (Nat.lt_succ_of_le hs), Option.getD_some]

private theorem readTable_step {p n limit k r s : ℕ} (hk : k + 1 ≤ limit)
    (hr : k + 1 + r ≤ limit) (hs : k + 1 + s ≤ limit) :
    readTable (donorMomentTable p n limit limit) (k + 1) r s =
      donorMomentStep p (readTable (donorMomentTable p n limit limit)) (k + 1) r s := by
  rw [readTable_prefix p n limit limit (k + 1) r s hk]
  conv_lhs => rw [donorMomentTable]
  have hSize : (donorMomentTable p n limit k).size = k + 1 := donorMomentTable_size p n limit k
  let row := momentGrid (limit - (k + 1))
    (donorMomentStep p (readTable (donorMomentTable p n limit k)) (k + 1))
  change readTable ((donorMomentTable p n limit k).push row) (k + 1) r s = _
  have hPush : ((donorMomentTable p n limit k).push row)[k + 1]? = some row := by
    rw [Array.getElem?_push, ite_eq_left hSize.symm]
  rw [readTable, hPush, Option.getD_some]
  unfold row momentGrid
  rw [Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some, Array.getElem?_ofFn,
    dite_eq_left (by omega), Option.getD_some]
  have hCache (j i l : ℕ) (hj : j ≤ k) :
      readTable (donorMomentTable p n limit k) j i l =
        readTable (donorMomentTable p n limit limit) j i l :=
    (readTable_prefix p n limit k j i l hj).trans (readTable_prefix p n limit limit j i l (by omega)).symm
  change donorMomentStep p (readTable (donorMomentTable p n limit k)) (k + 1) r s = _
  simp only [donorMomentStep, hCache (k + 1 - 1) _ _ (by omega),
    hCache (k + 1 - 2) _ _ (by omega), hCache (k + 1 - 3) _ _ (by omega),
    hCache (k + 1 - 4) _ _ (by omega)]

private abbrev DonorDraw (n : ℕ) := Sample (Fin (n + 1) × Fin 2)

private abbrev donorLaw (n : ℕ) : Measure (DonorDraw n) := law (Fin (n + 1) × Fin 2)

def donorDet {n : ℕ} (z : DonorDraw n) : ℝ := (normalizedGaussianWishart z).det.re

def coefficientWeight (p n k r s : ℕ) (y : DonorDraw n × DonorDraw n) : ℝ :=
  donorDet y.1 ^ r * donorDet y.2 ^ s * twoGiftCoefficient p k (donorDet y.1) (donorDet y.2)

private theorem donorDet_nat_integral {n : ℕ} (hn : 0 < n) (r : ℕ) :
    Integrable (fun y : DonorDraw n ↦ donorDet y ^ r) (donorLaw n) ∧
      (∫ y : DonorDraw n, donorDet y ^ r ∂donorLaw n) = (determinantMoment n r : ℝ) := by
  let f (y : DonorDraw n) := donorDet y ^ r
  have hf : Measurable f := measurable_normalizedDet.pow_const _
  have h0 : 0 ≤ᵐ[donorLaw n] f := ae_of_all _ fun y ↦ pow_nonneg (normalizedDet_nonneg y) _
  have h := normalizedWishartDet_nat_lintegral hn r
  change (∫⁻ y : DonorDraw n, ENNReal.ofReal (f y) ∂donorLaw n) = _ at h
  have hInt : Integrable f (donorLaw n) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (h0.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), h]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hf.aestronglyMeasurable, h, ENNReal.toReal_ofReal (by positivity)]
  push_cast [determinantMoment]
  rfl

private theorem coefficientWeight_zero (p n r s : ℕ) (y : DonorDraw n × DonorDraw n) :
    coefficientWeight p n 0 r s y = donorDet y.1 ^ r * donorDet y.2 ^ s := by
  simp only [coefficientWeight, twoGiftCoefficient_zero, mul_one]

private theorem coefficientWeight_step {p : ℕ} (hp : 0 < p) (n k r s : ℕ)
    (y : DonorDraw n × DonorDraw n) :
    coefficientWeight p n (k + 1) r s y =
      donorMomentStep p (fun j i l ↦ coefficientWeight p n j i l y) (k + 1) r s := by
  have he1 : k + 1 - 1 = k := by omega
  have he2 : k + 1 - 2 = k - 1 := by omega
  have he3 : k + 1 - 3 = k - 2 := by omega
  have he4 : k + 1 - 4 = k - 3 := by omega
  have hB2 : 2 ≤ k + 1 ↔ 1 ≤ k := by omega
  have hB3 : 3 ≤ k + 1 ↔ 2 ≤ k := by omega
  have hB4 : 4 ≤ k + 1 ↔ 3 ≤ k := by omega
  unfold coefficientWeight donorMomentStep
  rw [twoGiftCoefficient_succ hp]
  simp only [he1, he2, he3, he4, hB2, hB3, hB4, Nat.cast_add, Nat.cast_one]
  split_ifs <;> ring


private theorem donorMomentStep_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → ℕ → ℕ → Ω → ℝ) (p k r s : ℕ) (hk : 0 < k)
    (hOld : ∀ j < k, ∀ i l, Integrable (f j i l) μ) :
    Integrable (fun z ↦ donorMomentStep p (fun j i l ↦ f j i l z) k r s) μ ∧
      (∫ z, donorMomentStep p (fun j i l ↦ f j i l z) k r s ∂μ) =
        donorMomentStep p (fun j i l ↦ ∫ z, f j i l z ∂μ) k r s := by
  let T₁ (z : Ω) := ((k - 1 + p : ℕ) : ℝ) * f (k - 1) r s z
  let T₂ (z : Ω) := if 2 ≤ k then ((k - 2 + 2 * p : ℕ) : ℝ) *
    (f (k - 2) (r + 1) s z + f (k - 2) r (s + 1) z - 2 * f (k - 2) (r + 1) (s + 1) z) else 0
  let T₃ (z : Ω) := if 3 ≤ k then ((k - 3 + 3 * p : ℕ) : ℝ) * f (k - 3) (r + 1) (s + 1) z else 0
  let T₄ (z : Ω) := if 4 ≤ k then ((k - 4 + 4 * p : ℕ) : ℝ) * f (k - 4) (r + 2) (s + 2) z else 0
  have h₁ := hOld (k - 1) (by omega)
  have h₂ := hOld (k - 2) (by omega)
  have h₃ := hOld (k - 3) (by omega)
  have h₄ := hOld (k - 4) (by omega)
  have h₂a : Integrable (fun z ↦ f (k - 2) (r + 1) s z + f (k - 2) r (s + 1) z) μ :=
    (h₂ (r + 1) s).add (h₂ r (s + 1))
  have h₂b : Integrable (fun z ↦ 2 * f (k - 2) (r + 1) (s + 1) z) μ :=
    (h₂ (r + 1) (s + 1)).const_mul _
  have hI₁ : Integrable T₁ μ := (h₁ r s).const_mul _
  have hI₂ : Integrable T₂ μ := by
    unfold T₂
    by_cases h : 2 ≤ k
    · simp only [h, ite_true]
      exact (h₂a.sub h₂b).const_mul _
    · simp only [ite_eq_right h]
      exact integrable_zero Ω ℝ μ
  have hI₃ : Integrable T₃ μ := by
    unfold T₃
    by_cases h : 3 ≤ k
    · simp only [h, ite_true]
      exact (h₃ (r + 1) (s + 1)).const_mul _
    · simp only [ite_eq_right h]
      exact integrable_zero Ω ℝ μ
  have hI₄ : Integrable T₄ μ := by
    unfold T₄
    by_cases h : 4 ≤ k
    · simp only [h, ite_true]
      exact (h₄ (r + 2) (s + 2)).const_mul _
    · simp only [ite_eq_right h]
      exact integrable_zero Ω ℝ μ
  have hE₂ :
      (∫ z, T₂ z ∂μ) = if 2 ≤ k then ((k - 2 + 2 * p : ℕ) : ℝ) *
        ((∫ z, f (k - 2) (r + 1) s z ∂μ) + (∫ z, f (k - 2) r (s + 1) z ∂μ) -
          2 * ∫ z, f (k - 2) (r + 1) (s + 1) z ∂μ) else 0 := by
    unfold T₂
    by_cases h : 2 ≤ k
    · simp only [h, ite_true]
      rw [integral_const_mul, integral_sub h₂a h₂b, integral_add (h₂ (r + 1) s) (h₂ r (s + 1)),
        integral_const_mul]
    · simp [h]
  have hE₃ : (∫ z, T₃ z ∂μ) = if 3 ≤ k then ((k - 3 + 3 * p : ℕ) : ℝ) *
      (∫ z, f (k - 3) (r + 1) (s + 1) z ∂μ) else 0 := by
    unfold T₃
    by_cases h : 3 ≤ k <;> simp [h, integral_const_mul]
  have hE₄ : (∫ z, T₄ z ∂μ) = if 4 ≤ k then ((k - 4 + 4 * p : ℕ) : ℝ) *
      (∫ z, f (k - 4) (r + 2) (s + 2) z ∂μ) else 0 := by
    unfold T₄
    by_cases h : 4 ≤ k <;> simp [h, integral_const_mul]
  have hI₁₂ : Integrable (fun z ↦ T₁ z - T₂ z) μ := hI₁.sub hI₂
  have hI₁₂₃ : Integrable (fun z ↦ T₁ z - T₂ z + T₃ z) μ := hI₁₂.add hI₃
  refine ⟨(hI₁₂₃.sub hI₄).div_const _, ?_⟩
  change (∫ z, (T₁ z - T₂ z + T₃ z - T₄ z) / (k : ℝ) ∂μ) = _
  rw [integral_div, integral_sub hI₁₂₃ hI₄, integral_add hI₁₂ hI₃, integral_sub hI₁ hI₂,
    hE₂, hE₃, hE₄]
  unfold T₁ donorMomentStep
  rw [integral_const_mul]

theorem coefficientWeight_integrable {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (k r s : ℕ) : Integrable (coefficientWeight p n k r s) ((donorLaw n).prod (donorLaw n)) := by
  induction k using Nat.strong_induction_on generalizing r s with
  | h k ih =>
    cases k with
    | zero =>
      rw [show coefficientWeight p n 0 r s = _ from funext (coefficientWeight_zero p n r s)]
      exact (donorDet_nat_integral hn r).1.mul_prod (donorDet_nat_integral hn s).1
    | succ k =>
      rw [show coefficientWeight p n (k + 1) r s = _ from funext (coefficientWeight_step hp n k r s)]
      exact (donorMomentStep_integral _ (coefficientWeight p n) p (k + 1) r s (by omega) ih).1

private theorem cast_donorMomentStep (p k r s : ℕ) (older : ℕ → ℕ → ℕ → ℚ) :
    ((donorMomentStep p older k r s : ℚ) : ℝ) =
      donorMomentStep p (fun j i l ↦ (older j i l : ℝ)) k r s := by
  unfold donorMomentStep
  split_ifs <;> push_cast <;> rfl

theorem coefficientWeight_integral {p n limit : ℕ} (hp : 0 < p) (hn : 0 < n)
    (k r s : ℕ) (hr : k + r ≤ limit) (hs : k + s ≤ limit) :
    (∫ y, coefficientWeight p n k r s y ∂(donorLaw n).prod (donorLaw n)) =
      (readTable (donorMomentTable p n limit limit) k r s : ℝ) := by
  induction k using Nat.strong_induction_on generalizing r s with
  | h k ih =>
    cases k with
    | zero =>
      simp_rw [coefficientWeight_zero]
      rw [integral_prod_mul (fun y : DonorDraw n ↦ donorDet y ^ r)
        (fun y : DonorDraw n ↦ donorDet y ^ s),
        (donorDet_nat_integral hn r).2, (donorDet_nat_integral hn s).2,
        readTable_zero (by omega : r ≤ limit) (by omega : s ≤ limit), Rat.cast_mul]
    | succ k =>
      simp_rw [coefficientWeight_step hp]
      rw [(donorMomentStep_integral _ (coefficientWeight p n) p (k + 1) r s (by omega)
        (fun _ _ ↦ coefficientWeight_integrable hp hn _)).2,
        readTable_step (show k + 1 ≤ limit by omega) hr hs, cast_donorMomentStep]
      unfold donorMomentStep
      split_ifs <;> simp (disch := omega) [ih]

private abbrev DoubleDonor := DonorDraw 6 × DonorDraw 6
private abbrev FourRecipient := Sample (Fin 49 × (Fin 2 × Fin 2))
private abbrev TwoGiftSample := DoubleDonor × FourRecipient
private abbrev doubleDonorLaw : Measure DoubleDonor := (donorLaw 6).prod (donorLaw 6)
private abbrev fourRecipientLaw : Measure FourRecipient := law (Fin 49 × (Fin 2 × Fin 2))
private abbrev twoGiftLaw : Measure TwoGiftSample := doubleDonorLaw.prod fourRecipientLaw

private def twoGiftDensity (y : DoubleDonor) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2

private def twoGiftAngle (z : TwoGiftSample) : ℝ := recipientAngle (twoGiftDensity z.1) z.2

private theorem twoGiftDensity_posSemidef (y : DoubleDonor) : (twoGiftDensity y).PosSemidef :=
  (normalizedWishart_psd y.1).kronecker (normalizedWishart_psd y.2)

private theorem doubleDonor_trace_one_ae : ∀ᵐ y : DoubleDonor ∂doubleDonorLaw,
    (normalizedGaussianWishart y.1).trace = 1 ∧ (normalizedGaussianWishart y.2).trace = 1 := by
  have h := normalizedWishart_trace_one_ae (by decide : 0 < 7)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h] with y h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem twoGiftDensity_trace_one_ae : ∀ᵐ y : DoubleDonor ∂doubleDonorLaw,
    (twoGiftDensity y).trace = 1 :=
  doubleDonor_trace_one_ae.mono fun y h ↦ by rw [twoGiftDensity, Matrix.trace_kronecker, h.1, h.2, mul_one]

private theorem measurable_probeMatrix_entry {K : Type*} [Fintype K] {p : ℕ} (i j : K) :
    Measurable (fun x : Sample (Fin p × K) ↦ gaussianProbeMatrix x i j) := by
  simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
  fun_prop

private theorem measurable_twoGiftProbe :
    Measurable (fun z : TwoGiftSample ↦ gaussianProbeTrace (twoGiftDensity z.1) z.2) := by
  have hρ (i j : Fin 2 × Fin 2) : Measurable (fun y : DoubleDonor ↦ twoGiftDensity y i j) := by
    change Measurable (fun y : DoubleDonor ↦
      normalizedGaussianWishart y.1 i.1 j.1 * normalizedGaussianWishart y.2 i.2 j.2)
    have h (i j : Fin 2) : Measurable (fun y : DonorDraw 6 ↦ normalizedGaussianWishart y i j) := by
      unfold normalizedGaussianWishart
      change Measurable (fun y : DonorDraw 6 ↦ ((gaussianProbeMatrix y).trace.re)⁻¹ • gaussianProbeMatrix y i j)
      have hTr : Measurable (fun y : DonorDraw 6 ↦ (gaussianProbeMatrix y).trace.re) := by
        have h := measurable_gaussianProbeTrace (p := 7) (1 : Matrix (Fin 2) (Fin 2) ℂ)
        change Measurable (fun y : DonorDraw 6 ↦ gaussianProbeTrace 1 y) at h
        simpa only [gaussianProbeTrace, Matrix.one_mul] using h
      exact hTr.inv.smul (measurable_probeMatrix_entry i j)
    exact ((h i.1 j.1).comp measurable_fst).mul ((h i.2 j.2).comp measurable_snd)
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
    Finset.measurable_fun_sum _ fun j _ ↦ ((hρ i j).comp measurable_fst).mul
      ((measurable_probeMatrix_entry j i).comp measurable_snd))

private theorem measurable_twoGiftAngle : Measurable twoGiftAngle :=
  (measurable_twoGiftProbe.div ((measurable_gaussianProbeTrace 1).comp measurable_snd)).const_mul _

private theorem twoGiftAngle_nonneg (z : TwoGiftSample) : 0 ≤ twoGiftAngle z :=
  recipientAngle_nonneg _ (twoGiftDensity_posSemidef z.1) z.2

private theorem twoGiftAngle_pos_ae : ∀ᵐ z ∂twoGiftLaw, 0 < twoGiftAngle z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_twoGiftAngle)).mpr
  filter_upwards [twoGiftDensity_trace_one_ae] with y hy
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos (by decide : 0 < 49)
      (twoGiftDensity y) (twoGiftDensity_posSemidef y) hy, recipientTrace_ae_pos (by decide : 0 < 49)] with x hx hTr
  change 0 < recipientAngle (twoGiftDensity y) x
  unfold recipientAngle gaussianWishartNormalizedProbe
  have hId : gaussianProbeTrace (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x =
      (gaussianProbeMatrix x).trace.re := by simp only [gaussianProbeTrace, Matrix.one_mul]
  rw [hId]
  exact mul_pos (by norm_num [Fintype.card_prod]) (div_pos hx hTr)

open scoped Matrix.Norms.L2Operator in
private theorem twoGiftAngle_le_four_ae : ∀ᵐ z ∂twoGiftLaw, twoGiftAngle z ≤ 4 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_twoGiftAngle measurable_const)).mpr
  filter_upwards [twoGiftDensity_trace_one_ae] with y hy
  filter_upwards [recipientTrace_ae_pos (I := Fin 2 × Fin 2) (by decide : 0 < 49)] with x hx
  let τ := twoGiftDensity y
  let B := gaussianProbeMatrix x
  have hτ := twoGiftDensity_posSemidef y
  have hB := gaussianProbeMatrix_posSemidef x
  have hNorm : ‖τ‖ ≤ 1 := hτ.l2_opNorm_le_trace_re.trans (by simp [hy])
  have hNum : (τ * B).trace.re ≤ B.trace.re := by
    have hNormTrace := hB.norm_trace_mul_le τ
    rw [Matrix.trace_mul_comm] at hNormTrace
    exact (Complex.re_le_norm _).trans (hNormTrace.trans
      (mul_le_of_le_one_right hx.le hNorm))
  change recipientAngle τ x ≤ 4
  unfold recipientAngle gaussianWishartNormalizedProbe gaussianProbeTrace
  rw [Matrix.one_mul]
  change 4 * ((τ * B).trace.re / B.trace.re) ≤ 4
  have h := (div_le_one₀ hx).mpr hNum
  linarith

/-- The finite rational table gives the first twenty-four moments of the
actual angle after integrating over both independent native donors. -/
private theorem twoGiftAngle_nat_integral (k : ℕ) (hk : k ≤ 24) :
    Integrable (fun z ↦ twoGiftAngle z ^ k) twoGiftLaw ∧
      (∫ z, twoGiftAngle z ^ k ∂twoGiftLaw) = (twiceGiftMoment k : ℝ) := by
  let C : ℝ := 4 ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℕ)
  let f (y : DoubleDonor) := C * coefficientWeight 49 6 k 0 0 y
  have hC : 0 ≤ C := by unfold C; positivity
  have hPos : 0 ≤ᵐ[doubleDonorLaw] f := by
    filter_upwards [doubleDonor_trace_one_ae] with y hy
    unfold f coefficientWeight donorDet
    simp only [pow_zero, one_mul]
    exact mul_nonneg hC ((twoGift_conditional_angular_nat_lintegral (by decide)
      _ _ (normalizedWishart_psd y.1) (normalizedWishart_psd y.2) hy.1 hy.2 k).1)
  have hInt : Integrable f doubleDonorLaw :=
    (coefficientWeight_integrable (by decide : 0 < 49) (by decide : 0 < 6) k 0 0).const_mul _
  have hMoment : (∫ y, f y ∂doubleDonorLaw) = (twiceGiftMoment k : ℝ) := by
    unfold f
    rw [integral_const_mul, coefficientWeight_integral (by decide : 0 < 49) (by decide : 0 < 6)
      k 0 0 (by omega : k + 0 ≤ 24) (by omega : k + 0 ≤ 24)]
    unfold C twiceGiftMoment
    push_cast
    rfl
  have hL : (∫⁻ z, ENNReal.ofReal (twoGiftAngle z ^ k) ∂twoGiftLaw) = ENNReal.ofReal (twiceGiftMoment k : ℝ) := by
    rw [lintegral_prod _ (measurable_twoGiftAngle.pow_const k).ennreal_ofReal.aemeasurable,
      ← hMoment, ofReal_integral_eq_lintegral_ofReal hInt hPos]
    apply lintegral_congr_ae
    filter_upwards [doubleDonor_trace_one_ae] with y hy
    change (∫⁻ x, ENNReal.ofReal (recipientAngle (twoGiftDensity y) x ^ k) ∂fourRecipientLaw) = _
    rw [twoGiftDensity, (twoGift_conditional_angular_nat_lintegral (by decide : 0 < 49) _ _
      (normalizedWishart_psd y.1) (normalizedWishart_psd y.2) hy.1 hy.2 k).2]
    congr 1
    unfold f C coefficientWeight donorDet
    simp only [pow_zero, one_mul]
    ring
  have hPower0 : 0 ≤ᵐ[twoGiftLaw] fun z ↦ twoGiftAngle z ^ k :=
    ae_of_all _ fun z ↦ pow_nonneg (twoGiftAngle_nonneg z) _
  have hPower : Integrable (fun z ↦ twoGiftAngle z ^ k) twoGiftLaw := by
    refine ⟨(measurable_twoGiftAngle.pow_const k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hPower0.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hPower, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hPower0 hPower.aestronglyMeasurable, hL, ENNReal.toReal_ofReal]
  rw [← hMoment]
  exact integral_nonneg_of_ae hPos

private theorem gamma_ratio_eq_descFactorial {p k : ℕ} (hp : k < p) :
    Real.Gamma (p : ℝ) / Real.Gamma ((p : ℝ) - k) = ((p - 1).descFactorial k : ℝ) := by
  have hp' : p = (p - 1) + 1 := by omega
  have hk : p - k = (p - 1 - k) + 1 := by omega
  have hR : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hp'
  rw [← Nat.cast_sub hp.le, hk, Nat.cast_succ (p - 1 - k), hR,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have h := Nat.factorial_mul_descFactorial (n := p - 1) (k := k) (by omega)
  rw [div_eq_iff (by positivity : ((p - 1 - k).factorial : ℝ) ≠ 0)]
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

private theorem twiceGiftBeta_nonneg (k : ℕ) : 0 ≤ twiceGiftBeta k := by
  unfold twiceGiftBeta
  positivity

private theorem twiceGiftBeta_eq_gamma {k : ℕ} (hk : k < 49) :
    (twiceGiftBeta k : ℝ) =
      (4 : ℝ) ^ (-(k : ℝ)) * (Real.Gamma (49 - k) * Real.Gamma 196 /
        (Real.Gamma 49 * Real.Gamma (196 - (k : ℝ)))) := by
  have h₄ : k < 196 := by omega
  have hz : 0 < (49 : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  have hz₄ : 0 < (196 : ℝ) - k := sub_pos.mpr (by exact_mod_cast h₄)
  have hG := gamma_ratio_eq_descFactorial hk
  have hG₄ := gamma_ratio_eq_descFactorial h₄
  simp only [Nat.cast_ofNat] at hG hG₄
  unfold twiceGiftBeta
  push_cast
  change ((196 - 1).descFactorial k : ℝ) / (4 ^ k * ((49 - 1).descFactorial k : ℝ)) = _
  rw [← hG₄, ← hG, Real.rpow_neg (by positivity), Real.rpow_natCast]
  field_simp [(Real.Gamma_pos_of_pos hz).ne', (Real.Gamma_pos_of_pos hz₄).ne',
    (Real.Gamma_pos_of_pos (by norm_num : 0 < (49 : ℝ))).ne']

private theorem twoGiftAngle_inverse_nat_le {k : ℕ} (hk : k < 49) :
    Integrable (fun z ↦ (twoGiftAngle z ^ k)⁻¹) twoGiftLaw ∧
      (∫ z, (twoGiftAngle z ^ k)⁻¹ ∂twoGiftLaw) ≤ (twiceGiftBeta k : ℝ) := by
  let g (z : TwoGiftSample) := (twoGiftAngle z ^ k)⁻¹
  have hg : Measurable g := (measurable_twoGiftAngle.pow_const _).inv
  have hG : 0 ≤ᵐ[twoGiftLaw] g := ae_of_all _ fun z ↦ inv_nonneg.mpr (pow_nonneg (twoGiftAngle_nonneg z) _)
  have hM : (∫⁻ z, ENNReal.ofReal (g z) ∂twoGiftLaw) ≤ ENNReal.ofReal (twiceGiftBeta k : ℝ) := by
    rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : DoubleDonor, ENNReal.ofReal (twiceGiftBeta k : ℝ) ∂doubleDonorLaw := by
        apply lintegral_mono_ae
        filter_upwards [twoGiftDensity_trace_one_ae] with y hy
        have h := checkerboardSeven_fixedDensity_angular_inverse_le hk (by decide)
          (twoGiftDensity y) (twoGiftDensity_posSemidef y) hy
        change (∫⁻ x, ENNReal.ofReal (recipientAngle (twoGiftDensity y) x ^ (-(k : ℝ)))
          ∂fourRecipientLaw) ≤ ENNReal.ofReal ((4 : ℝ) ^ (-(k : ℝ))) *
            ENNReal.ofReal (Real.Gamma (49 - k) * Real.Gamma 196 /
              (Real.Gamma 49 * Real.Gamma (196 - (k : ℝ)))) at h
        rw [← ENNReal.ofReal_mul (by positivity), ← twiceGiftBeta_eq_gamma hk] at h
        apply h.trans_eq' ?_
        apply lintegral_congr
        intro x
        change ENNReal.ofReal (recipientAngle (twoGiftDensity y) x ^ (-(k : ℝ))) =
          ENNReal.ofReal ((recipientAngle (twoGiftDensity y) x ^ k)⁻¹)
        rw [Real.rpow_neg (recipientAngle_nonneg _ (twoGiftDensity_posSemidef y) x), Real.rpow_natCast]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hInt : Integrable g twoGiftLaw := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hG.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact hM.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG hg.aestronglyMeasurable, ← ENNReal.toReal_ofReal
    (by exact_mod_cast twiceGiftBeta_nonneg k : (0 : ℝ) ≤ twiceGiftBeta k)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hM

private def giftCenter : ℚ := 21 / 20

private def shiftedGiftAngle (z : TwoGiftSample) : ℝ := twoGiftAngle z / (giftCenter : ℝ)

private theorem shiftedGiftAngle_measurable : Measurable shiftedGiftAngle :=
  measurable_twoGiftAngle.div_const _

private theorem twiceGiftShiftedMoment_eq_integral (k : ℕ) (hk : k ≤ 24) :
    Integrable (fun z ↦ (1 - shiftedGiftAngle z) ^ k) twoGiftLaw ∧
      (∫ z, (1 - shiftedGiftAngle z) ^ k ∂twoGiftLaw) = (twiceGiftShiftedMoment k : ℝ) := by
  let f (j : ℕ) (z : TwoGiftSample) :=
    (Nat.choose k j : ℝ) * (-20 / 21) ^ j * twoGiftAngle z ^ j
  have hInt (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : Integrable (f j) twoGiftLaw := by
    have h : j ≤ 24 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
    exact (twoGiftAngle_nat_integral j h).1.const_mul _
  have hEq (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : (∫ z, f j z ∂twoGiftLaw) =
      (Nat.choose k j : ℝ) * (-20 / 21) ^ j * twiceGiftMoment j := by
    have h : j ≤ 24 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
    unfold f
    rw [integral_const_mul, (twoGiftAngle_nat_integral j h).2]
  have hBin (z : TwoGiftSample) : (1 - shiftedGiftAngle z) ^ k =
      ∑ j ∈ Finset.range (k + 1), f j z := by
    rw [show 1 - shiftedGiftAngle z = (-20 / 21 : ℝ) * twoGiftAngle z + 1 by
      unfold shiftedGiftAngle giftCenter
      push_cast
      ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hBin]
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt]
  unfold twiceGiftShiftedMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hEq j hj]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div,
    Rat.cast_neg, Rat.cast_ofNat]

open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper sqrt_le_sqrtUpper)
open PEPSProofs.ReadoutBorn.SevenDimerCertificate (radialMajorantQ_cast inverse_eightThird_le_taylor_twelve)

private def giftTaylorPolynomial (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 12, (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - x) ^ j

private def shiftedTailTerm (k : ℕ) : ℚ :=
  sqrtUpper (twiceGiftShiftedMoment 24 * twiceGiftBeta (2 * k))

private theorem shiftedRemainder_le {k : ℕ} (hk : 2 * k < 49) :
    Integrable (fun z : TwoGiftSample ↦ (1 - shiftedGiftAngle z) ^ 12 * (twoGiftAngle z ^ k)⁻¹)
      (twoGiftLaw) ∧
    (∫ z : TwoGiftSample, (1 - shiftedGiftAngle z) ^ 12 * (twoGiftAngle z ^ k)⁻¹ ∂twoGiftLaw) ≤
      (shiftedTailTerm k : ℝ) := by
  let f (z : TwoGiftSample) := (1 - shiftedGiftAngle z) ^ (12 : ℕ)
  let g (z : TwoGiftSample) := (twoGiftAngle z ^ k)⁻¹
  have hf : Measurable f := (measurable_const.sub (shiftedGiftAngle_measurable)).pow_const _
  have hg : Measurable g := (measurable_twoGiftAngle.pow_const _).inv
  have hfLp : MemLp f 2 (twoGiftLaw) := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    simpa only [f, ← pow_mul, show 12 * 2 = 24 by decide] using (twiceGiftShiftedMoment_eq_integral 24 (by decide)).1
  have hInv := twoGiftAngle_inverse_nat_le hk
  have hgLp : MemLp g 2 (twoGiftLaw) := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    simpa only [g, ← inv_pow, ← pow_mul, Nat.mul_comm k 2] using hInv.1
  have hNN : 0 ≤ᵐ[twoGiftLaw] f := ae_of_all _ fun _ ↦ by unfold f; positivity
  have hgNN : 0 ≤ᵐ[twoGiftLaw] g :=
    twoGiftAngle_pos_ae.mono fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx.le _)
  have hBound := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hNN hgNN
    (by simpa using hfLp) (by simpa using hgLp)
  simp only [f, g, Real.rpow_ofNat, ← pow_mul, show (12 : ℕ) * 2 = 24 by decide,
    ← Real.sqrt_eq_rpow, inv_pow, Nat.mul_comm k 2] at hBound
  have hC := (twiceGiftShiftedMoment_eq_integral 24 (by decide)).2
  have hC0 : 0 ≤ (twiceGiftShiftedMoment 24 : ℝ) := by
    rw [← hC]
    exact integral_nonneg fun _ ↦ by positivity
  have hCQ : 0 ≤ twiceGiftShiftedMoment 24 := by exact_mod_cast hC0
  refine ⟨hfLp.integrable_mul hgLp, hBound.trans ?_⟩
  rw [hC, ← Real.sqrt_mul hC0]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv.2 hC0)).trans ?_
  simpa only [Rat.cast_mul, shiftedTailTerm] using
    sqrt_le_sqrtUpper (mul_nonneg hCQ (twiceGiftBeta_nonneg (2 * k)))

private def shiftedPolynomial : ℚ :=
  ((List.range 12).map fun j ↦ inverseTaylorCoeff (8 / 3) j * twiceGiftShiftedMoment j).sum

private theorem shiftedPolynomial_integral :
    Integrable (fun z : TwoGiftSample ↦ giftTaylorPolynomial (shiftedGiftAngle z)) (twoGiftLaw) ∧
      (∫ z : TwoGiftSample, giftTaylorPolynomial (shiftedGiftAngle z) ∂twoGiftLaw) =
        (shiftedPolynomial : ℝ) := by
  have hInt (j : ℕ) (hj : j ∈ Finset.range 12) :
      Integrable (fun z : TwoGiftSample ↦ (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - shiftedGiftAngle z) ^ j)
        (twoGiftLaw) := (twiceGiftShiftedMoment_eq_integral j
          ((Nat.le_of_lt (Finset.mem_range.mp hj)).trans (by decide))).1.const_mul _
  unfold giftTaylorPolynomial
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt, shiftedPolynomial, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, (twiceGiftShiftedMoment_eq_integral j
    ((Nat.le_of_lt (Finset.mem_range.mp hj)).trans (by decide))).2]
  simp only [Function.comp_apply, Rat.cast_mul]

private theorem shiftedAngular_inverse_le :
    Integrable (fun z : TwoGiftSample ↦ shiftedGiftAngle z ^ (-(8 / 3 : ℝ))) (twoGiftLaw) ∧
      (∫ z : TwoGiftSample, shiftedGiftAngle z ^ (-(8 / 3 : ℝ)) ∂twoGiftLaw) ≤
        (twiceGiftAngularUpper : ℝ) := by
  let μ := twoGiftLaw
  let c := giftCenter
  let X (z : TwoGiftSample) := twoGiftAngle z
  let Y (z : TwoGiftSample) := shiftedGiftAngle z
  let T (z : TwoGiftSample) := giftTaylorPolynomial (Y z)
  let r (k : ℕ) (z : TwoGiftSample) := (1 - Y z) ^ 12 * (X z ^ k)⁻¹
  let R (z : TwoGiftSample) := (c : ℝ) ^ 3 * r 3 z + 12 * (c : ℝ) ^ 2 * r 2 z + 78 * (c : ℝ) * r 1 z
  let f (z : TwoGiftSample) := Y z ^ (-(8 / 3 : ℝ))
  have hc' : (1 : ℝ) ≤ c := by norm_num [c, giftCenter]
  have hc₀ : 0 < (c : ℝ) := zero_lt_one.trans_le hc'
  have hX := twoGiftAngle_pos_ae
  have hY : ∀ᵐ z ∂μ, 0 < Y z := hX.mono fun _ hz ↦ div_pos hz hc₀
  have hT := shiftedPolynomial_integral
  have h₁ := shiftedRemainder_le (k := 1) (by decide)
  have h₂ := shiftedRemainder_le (k := 2) (by decide)
  have h₃ := shiftedRemainder_le (k := 3) (by decide)
  have hI₃ : Integrable (fun z ↦ (c : ℝ) ^ 3 * r 3 z) μ := h₃.1.const_mul _
  have hI₂ : Integrable (fun z ↦ 12 * (c : ℝ) ^ 2 * r 2 z) μ := h₂.1.const_mul _
  have hI₁ : Integrable (fun z ↦ 78 * (c : ℝ) * r 1 z) μ := h₁.1.const_mul _
  have hI₃₂ : Integrable (fun z ↦ (c : ℝ) ^ 3 * r 3 z + 12 * (c : ℝ) ^ 2 * r 2 z) μ := hI₃.add hI₂
  have hR : Integrable R μ := hI₃₂.add hI₁
  have hRest : Integrable (fun z ↦ T z + 1701 / 1000 * R z) μ := hT.1.add (hR.const_mul _)
  have hf : Measurable f := (shiftedGiftAngle_measurable).pow_const _
  have hf0 : 0 ≤ᵐ[μ] f := hY.mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  have hBound : ∀ᵐ z ∂μ, f z ≤ T z + 1701 / 1000 * R z := by
    filter_upwards [hX, hY, twoGiftAngle_le_four_ae] with z hx hy hz
    have h7 : Y z ≤ 7 := (div_le_self hx.le hc').trans (hz.trans (by norm_num))
    have h : Y z ^ (-(8 / 3 : ℝ)) ≤ giftTaylorPolynomial (Y z) +
        1701 / 1000 * ((1 - Y z) ^ 12 * ((Y z ^ 3)⁻¹ + 12 * (Y z ^ 2)⁻¹ + 78 * (Y z)⁻¹)) := by
      exact inverse_eightThird_le_taylor_twelve hy h7
    have hScale (k : ℕ) : (Y z ^ k)⁻¹ = (c : ℝ) ^ k * (X z ^ k)⁻¹ := by
      change ((X z / (c : ℝ)) ^ k)⁻¹ = _
      rw [div_pow, inv_div, div_eq_mul_inv]
    have hScaleOne : (Y z)⁻¹ = (c : ℝ) * (X z)⁻¹ := by
      simpa only [pow_one] using hScale 1
    rw [hScale 3, hScale 2, hScaleOne] at h
    convert h using 1
    unfold R r
    simp only [pow_one]
    ring
  have hfInt : Integrable f μ := hRest.mono' hf.aestronglyMeasurable (by
    filter_upwards [hf0, hBound] with z hNN hle
    rwa [Real.norm_of_nonneg hNN])
  refine ⟨hfInt, ?_⟩
  calc
    _ ≤ ∫ z, T z + 1701 / 1000 * R z ∂μ := integral_mono_ae hfInt hRest hBound
    _ = (shiftedPolynomial : ℝ) +
        (1701 / 1000 : ℝ) * ((c : ℝ) ^ 3 * (∫ z, r 3 z ∂μ) +
          12 * (c : ℝ) ^ 2 * (∫ z, r 2 z ∂μ) + 78 * (c : ℝ) * ∫ z, r 1 z ∂μ) := by
      rw [integral_add hT.1 (hR.const_mul _), integral_const_mul, hT.2]
      unfold R
      rw [integral_add hI₃₂ hI₁, integral_add hI₃ hI₂, integral_const_mul,
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      have hUpper : (twiceGiftAngularUpper : ℝ) = (shiftedPolynomial : ℝ) +
          1701 / 1000 * ((c : ℝ) ^ 3 * (shiftedTailTerm 3 : ℝ) +
            12 * (c : ℝ) ^ 2 * (shiftedTailTerm 2 : ℝ) + 78 * (c : ℝ) * (shiftedTailTerm 1 : ℝ)) := by
        unfold twiceGiftAngularUpper shiftedPolynomial c giftCenter shiftedTailTerm
        push_cast
        ring
      rw [hUpper]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left h₃.2 (pow_nonneg hc₀.le 3))
          (mul_le_mul_of_nonneg_left h₂.2 (by positivity : 0 ≤ (12 : ℝ) * (c : ℝ) ^ (2 : ℕ))))
          (mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ (78 : ℝ) * (c : ℝ))))
        (by norm_num : (0 : ℝ) ≤ 1701 / 1000)) _

private theorem twoGiftAngle_inverse_le :
    (∫⁻ z, ENNReal.ofReal (twoGiftAngle z ^ (-(8 / 3 : ℝ))) ∂twoGiftLaw) ≤
      ENNReal.ofReal ((giftCenter : ℝ) ^ (-(8 / 3 : ℝ)) * (twiceGiftAngularUpper : ℝ)) := by
  have hc : (0 : ℝ) < giftCenter := by norm_num [giftCenter]
  have hS := shiftedAngular_inverse_le
  have hNN : 0 ≤ᵐ[twoGiftLaw] fun z ↦ shiftedGiftAngle z ^ (-(8 / 3 : ℝ)) :=
    ae_of_all _ fun z ↦ Real.rpow_nonneg (div_nonneg (twoGiftAngle_nonneg z) hc.le) _
  have hEq : (fun z ↦ ENNReal.ofReal (twoGiftAngle z ^ (-(8 / 3 : ℝ)))) =ᵐ[twoGiftLaw]
      fun z ↦ ENNReal.ofReal ((giftCenter : ℝ) ^ (-(8 / 3 : ℝ))) *
        ENNReal.ofReal (shiftedGiftAngle z ^ (-(8 / 3 : ℝ))) := by
    apply ae_of_all
    intro z
    have hScale : (giftCenter : ℝ) * (twoGiftAngle z / (giftCenter : ℝ)) = twoGiftAngle z := by
      rw [mul_div_left_comm, div_self hc.ne', mul_one]
    dsimp only
    unfold shiftedGiftAngle
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
      ← Real.mul_rpow hc.le (div_nonneg (twoGiftAngle_nonneg z) hc.le), hScale]
  rw [lintegral_congr_ae hEq, lintegral_const_mul _ (shiftedGiftAngle_measurable.pow_const _).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hS.1 hNN, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS.2 (Real.rpow_nonneg hc.le _))

private theorem twoGiftRadial_lintegral :
    (∫⁻ z : TwoGiftSample, ENNReal.ofReal (gaussianProbeTrace (twoGiftDensity z.1) z.2 ^ (-(8 / 3 : ℝ)))
        ∂twoGiftLaw) =
      ENNReal.ofReal (checkerboardSevenRadialMoment 196 (8 / 3)) *
        ∫⁻ z, ENNReal.ofReal (twoGiftAngle z ^ (-(8 / 3 : ℝ))) ∂twoGiftLaw := by
  let R := ENNReal.ofReal (checkerboardSevenRadialMoment 196 (8 / 3))
  let Q (z : TwoGiftSample) := ENNReal.ofReal (twoGiftAngle z ^ (-(8 / 3 : ℝ)))
  have hQ : Measurable Q := (measurable_twoGiftAngle.pow_const _).ennreal_ofReal
  have h := gaussianWishartRadial_rpow_lintegral (I := Fin 2 × Fin 2) (p := 49) (s := -(8 / 3 : ℝ))
    (by decide) (by norm_num [Fintype.card_prod])
  have hRad :
      (∫⁻ x : FourRecipient, ENNReal.ofReal (gaussianWishartRadial x ^ (-(8 / 3 : ℝ))) ∂fourRecipientLaw) = R := by
    convert h using 1
    simp only [R, checkerboardSevenRadialMoment, neg_neg, sub_eq_add_neg]
    norm_num [Fintype.card_prod]
    ring
  rw [lintegral_prod _ (measurable_twoGiftProbe.pow_const _).ennreal_ofReal.aemeasurable,
    lintegral_prod _ hQ.aemeasurable, ← lintegral_const_mul R hQ.lintegral_prod_right']
  apply lintegral_congr
  intro y
  rw [recipientProbe_radial_angle_lintegral (by decide : 0 < 49) _ (twoGiftDensity_posSemidef y), hRad]
  rfl

/-- The remaining dimension-seven singleton endpoint, under the original
three independent Gaussian draws with both trace-normalized donor densities. -/
theorem native_twoGift_endpoint :
    (∫⁻ z : (Sample (Fin 2 × Fin 7) × Sample (Fin 2 × Fin 7)) × Sample (Fin 49 × (Fin 7 × Fin 7)),
      ENNReal.ofReal (gaussianProbeTrace (donorDensity z.1.1 ⊗ₖ donorDensity z.1.2) z.2 ^ (-(8 / 3 : ℝ)))
      ∂((law (Fin 2 × Fin 7)).prod (law (Fin 2 × Fin 7))).prod (law (Fin 49 × (Fin 7 × Fin 7)))) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inl 0) 2 : ℝ) := by
  let f (t : ℝ) := ENNReal.ofReal (t ^ (-(8 / 3 : ℝ)))
  have hf : Measurable f := ((measurable_id' (α := ℝ)).pow_const _).ennreal_ofReal
  have hNative := native_twoGift_lintegral (D := 7) (by decide) 49 f hf
  change (∫⁻ z : (Sample (Fin 2 × Fin 7) × Sample (Fin 2 × Fin 7)) × Sample (Fin 49 × (Fin 7 × Fin 7)),
    ENNReal.ofReal (gaussianProbeTrace (donorDensity z.1.1 ⊗ₖ donorDensity z.1.2) z.2 ^ (-(8 / 3 : ℝ)))
    ∂((law (Fin 2 × Fin 7)).prod (law (Fin 2 × Fin 7))).prod (law (Fin 49 × (Fin 7 × Fin 7)))) =
      (∫⁻ z : TwoGiftSample, ENNReal.ofReal (gaussianProbeTrace (twoGiftDensity z.1) z.2 ^ (-(8 / 3 : ℝ)))
        ∂twoGiftLaw) at hNative
  rw [hNative, twoGiftRadial_lintegral]
  let R := checkerboardSevenRadialMoment 196 (8 / 3)
  let U : ℝ := twiceGiftAngularUpper
  let A := (giftCenter : ℝ) ^ (-(8 / 3 : ℝ)) * U
  let p : ℝ := checkerboardSevenInverseEndpoint (.inl 0) 2
  have hc : (0 : ℝ) < giftCenter := by norm_num [giftCenter]
  have hR : 0 ≤ R := by
    unfold R checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos (by norm_num : 0 < (196 : ℝ) - 8 / 3),
      Real.Gamma_pos_of_pos (by norm_num : 0 < (196 : ℝ))]
  have hNN : 0 ≤ᵐ[twoGiftLaw] fun z ↦ shiftedGiftAngle z ^ (-(8 / 3 : ℝ)) :=
    ae_of_all _ fun z ↦ Real.rpow_nonneg (div_nonneg (twoGiftAngle_nonneg z) hc.le) _
  have hU : 0 ≤ U := (integral_nonneg_of_ae hNN).trans shiftedAngular_inverse_le.2
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hc.le _) hU
  have hp : 0 ≤ p := by unfold p checkerboardSevenInverseEndpoint; positivity
  have hCubeA : A ^ 3 = U ^ 3 / (giftCenter : ℝ) ^ 8 := by
    have hPow : ((giftCenter : ℝ) ^ (8 / 3 : ℝ)) ^ (3 : ℕ) = (giftCenter : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
      norm_num [Real.rpow_natCast]
    unfold A
    rw [mul_pow, Real.rpow_neg hc.le, inv_pow, hPow, inv_mul_eq_div]
  have hQ : checkerboardSevenRadialMajorant 196 * A ^ 3 ≤ p ^ 3 := by
    rw [hCubeA]
    have hRat : radialMajorantQ 196 * twiceGiftAngularUpper ^ 3 / giftCenter ^ 8 ≤
        checkerboardSevenInverseEndpoint (.inl 0) 2 ^ 3 := twiceGift_numeric_check
    have h : ((radialMajorantQ 196 * twiceGiftAngularUpper ^ 3 / giftCenter ^ 8 : ℚ) : ℝ) ≤
        ((checkerboardSevenInverseEndpoint (.inl 0) 2 ^ 3 : ℚ) : ℝ) := Rat.cast_le.mpr hRat
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, radialMajorantQ_cast, mul_div_assoc] at h
    exact h
  have hMoment : R * A ≤ p := by
    have h3 : (R * A) ^ 3 ≤ p ^ 3 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (checkerboardSeven_radial_cube_le_majorant (by norm_num : (14 : ℝ) ≤ 196))
        (pow_nonneg hA _)).trans hQ
    by_contra! hlt
    exact (not_lt_of_ge h3) (pow_lt_pow_left₀ hlt hp (by decide : 3 ≠ 0))
  refine (mul_le_mul' le_rfl twoGiftAngle_inverse_le).trans ?_
  rw [← ENNReal.ofReal_mul hR]
  exact ENNReal.ofReal_le_ofReal hMoment

#print axioms seedWishartDet_nat_lintegral
#print axioms normalizedWishartDet_nat_lintegral
#print axioms recipientProbe_radial_angle_lintegral
#print axioms twoGift_conditional_angular_nat_lintegral
#print axioms twoGiftAngle_nat_integral
#print axioms twiceGift_numeric_check
#print axioms native_twoGift_endpoint

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
