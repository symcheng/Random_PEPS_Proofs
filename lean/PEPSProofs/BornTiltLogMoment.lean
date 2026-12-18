import PEPSProofs.BornTiltGammaStep

/-! Uniform absolute log moments of insertion ratios, including the
same-sample local Born tilt at an ordinary site. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- A uniform absolute-log moment bound for an ordinary Gaussian readout. -/
def bornProbeLogMomentBound (p : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ t) * (bornGammaMeanMoment p 1 + bornGammaMeanMoment p (-1))

/-- The Hölder constant for a logarithm, an ordinary tilt numerator and
an ordinary tilt denominator on one Gaussian draw. -/
def bornTiltLogMomentBound (p : ℕ) (t : ℝ) : ℝ≥0∞ :=
  let term (s : ℝ) :=
    bornGammaMeanMoment p s ^ (1 / 6 : ℝ) *
      bornGammaMeanMoment p 6 ^ (1 / 6 : ℝ) * bornGammaMeanMoment p (-(3 / 2)) ^ (2 / 3 : ℝ)
  ENNReal.ofReal ((6 * t) ^ t) * (term 1 + term (-1))

theorem bornProbeLogMomentBound_ne_top (p : ℕ) (t : ℝ) :
    bornProbeLogMomentBound p t ≠ ∞ := by
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)

theorem bornTiltLogMomentBound_ne_top (p : ℕ) (t : ℝ) :
    bornTiltLogMomentBound p t ≠ ∞ := by
  have h (s : ℝ) : bornGammaMeanMoment p s ≠ ∞ := ENNReal.ofReal_ne_top
  have hp (s : ℝ) : bornGammaMeanMoment p s ^ (1 / 6 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (h s)
  have hm : bornGammaMeanMoment p (-(3 / 2)) ^ (2 / 3 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (h _)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (hp 1) (hp 6)) hm,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hp (-1)) (hp 6)) hm⟩)

theorem abs_log_rpow_le_scaled_rpow {x t δ : ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) (hδ : 0 < δ) :
    |Real.log x| ^ t ≤ (t / δ) ^ t * (x ^ δ + x ^ (-δ)) := by
  have hη : 0 < δ / t := div_pos hδ ht
  have hp (s : ℝ) : (x ^ s / (δ / t)) ^ t = (t / δ) ^ t * x ^ (s * t) := by
    rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hx _) (inv_nonneg.mpr hη.le),
      ← Real.rpow_mul hx, inv_div, mul_comm]
  have hk : 0 ≤ (t / δ) ^ t := Real.rpow_nonneg (div_nonneg ht.le hδ.le) _
  rcases le_total 0 (Real.log x) with h | h
  · rw [abs_of_nonneg h]
    calc
      _ ≤ (x ^ (δ / t) / (δ / t)) ^ t :=
        Real.rpow_le_rpow h (Real.log_le_rpow_div hx hη) ht.le
      _ = (t / δ) ^ t * x ^ δ := by rw [hp, div_mul_cancel₀ δ ht.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hx _)) hk
  · rw [abs_of_nonpos h]
    have hNeg : -Real.log x ≤ x ^ (-(δ / t)) / (δ / t) := by
      simpa only [neg_div, neg_neg] using neg_le_neg (Real.neg_rpow_div_le_log hx hη)
    calc
      _ ≤ (x ^ (-(δ / t)) / (δ / t)) ^ t :=
        Real.rpow_le_rpow (neg_nonneg.mpr h) hNeg ht.le
      _ = (t / δ) ^ t * x ^ (-δ) := by rw [hp, neg_mul, div_mul_cancel₀ δ ht.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hx _)) hk

theorem lintegral_ofReal_le_scaled_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f u v : Ω → ℝ) {k : ℝ} (hk : 0 ≤ k) (hu : Measurable u) (hv : Measurable v)
    (hNu : ∀ᵐ x ∂μ, 0 ≤ u x) (hNv : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hle : ∀ᵐ x ∂μ, f x ≤ k * (u x + v x)) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal k * ((∫⁻ x, ENNReal.ofReal (u x) ∂μ) + ∫⁻ x, ENNReal.ofReal (v x) ∂μ) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal k * (ENNReal.ofReal (u x) + ENNReal.ofReal (v x)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hNu, hNv, hle] with x hux hvx hx
      rw [← ENNReal.ofReal_add hux hvx, ← ENNReal.ofReal_mul hk]
      exact ENNReal.ofReal_le_ofReal hx
    _ = _ := by
      have hm : Measurable (fun x ↦ ENNReal.ofReal (u x) + ENNReal.ofReal (v x)) :=
        hu.ennreal_ofReal.add hv.ennreal_ofReal
      rw [lintegral_const_mul _ hm, lintegral_add_left hu.ennreal_ofReal]

private theorem integrable_and_integral_le_ofReal_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {K : ℝ≥0∞} (hf : Measurable f) (h₀ : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hK : K ≠ ∞) (hMean : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ K) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K.toReal := by
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h₀).mpr
    (hMean.trans_lt (lt_top_iff_ne_top.mpr hK))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hK hMean

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} {t : ℝ}

/-- Uniform absolute log moment of a Gaussian probe at a trace-one cavity. -/
theorem gaussianProbeTrace_abs_log_lintegral (hp : 1 < p) (ht : 0 < t)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (htτ : τ.trace = 1) :
    (∫⁻ x, ENNReal.ofReal (|Real.log (gaussianProbeTrace τ x)| ^ t) ∂law (Fin p × I)) ≤
      bornProbeLogMomentBound p t := by
  let μ := law (Fin p × I)
  let R := gaussianProbeTrace (p := p) τ
  have hR : Measurable R := measurable_gaussianProbeTrace τ
  have hRN : ∀ᵐ x ∂μ, 0 ≤ R x := (gaussianProbeTrace_ae_pos hp τ hτ htτ).mono fun _ hx ↦ hx.le
  have hReal : (1 : ℝ) < p := by exact_mod_cast hp
  have hM (s : ℝ) (hs : s ≤ 0 ∨ 1 ≤ s) (hs' : 0 < (p : ℝ) + s) :
      (∫⁻ x, ENNReal.ofReal (R x ^ s) ∂μ) ≤ bornGammaMeanMoment p s :=
    gaussianProbeTrace_rpow_lintegral_le_gamma (zero_lt_one.trans hp) τ hτ htτ hs hs'
  have hLe : ∀ᵐ x ∂μ, |Real.log (R x)| ^ t ≤ t ^ t * (R x ^ (1 : ℝ) + R x ^ (-1 : ℝ)) := by
    filter_upwards [hRN] with x hx
    simpa only [div_one] using abs_log_rpow_le_scaled_rpow hx ht zero_lt_one
  refine (lintegral_ofReal_le_scaled_sum μ _ _ _ (Real.rpow_nonneg ht.le _)
    (hR.pow_const _) (hR.pow_const _) (hRN.mono fun _ hx ↦ Real.rpow_nonneg hx _)
    (hRN.mono fun _ hx ↦ Real.rpow_nonneg hx _) hLe).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (hM 1 (Or.inr le_rfl) (by linarith))
    (hM (-1) (Or.inl (by norm_num)) (by linarith))) zero_le

/-- The same absolute log moment as an integrable real expectation. -/
theorem gaussianProbeTrace_abs_log_moment (hp : 1 < p) (ht : 0 < t)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (htτ : τ.trace = 1) :
    let f := fun x : Sample (Fin p × I) ↦ |Real.log (gaussianProbeTrace τ x)| ^ t
    Integrable f (law (Fin p × I)) ∧ (∫ x, f x ∂law (Fin p × I)) ≤ (bornProbeLogMomentBound p t).toReal := by
  intro f
  apply integrable_and_integral_le_ofReal_lintegral_le _
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (bornProbeLogMomentBound_ne_top p t)
    (gaussianProbeTrace_abs_log_lintegral hp ht τ hτ htτ)
  simp only [← Real.norm_eq_abs]
  fun_prop

/-- Uniform higher absolute log moments with the local Born tilt. The
three cavity matrices may all differ and all use the same Gaussian draw. -/
theorem gaussianProbeTrace_bornTilt_abs_log_lintegral (hp : 1 < p) (ht : 0 < t)
    (τ τ₀ τb : Matrix I I ℂ) (hτ : τ.PosSemidef) (htτ : τ.trace = 1)
    (hτ₀ : τ₀.PosSemidef) (htτ₀ : τ₀.trace = 1) (hτb : τb.PosSemidef) (htτb : τb.trace = 1) :
    (∫⁻ x, ENNReal.ofReal (|Real.log (gaussianProbeTrace τ x)| ^ t *
      (gaussianProbeTrace τ₀ x / gaussianProbeTrace τb x)) ∂law (Fin p × I)) ≤
      bornTiltLogMomentBound p t := by
  let μ := law (Fin p × I)
  let X := gaussianProbeTrace (p := p) τ
  let Y := gaussianProbeTrace (p := p) τ₀
  let Z := gaussianProbeTrace (p := p) τb
  have hX : Measurable X := measurable_gaussianProbeTrace τ
  have hY : Measurable Y := measurable_gaussianProbeTrace τ₀
  have hZ : Measurable Z := measurable_gaussianProbeTrace τb
  have hXN : ∀ᵐ x ∂μ, 0 ≤ X x := (gaussianProbeTrace_ae_pos hp τ hτ htτ).mono fun _ hx ↦ hx.le
  have hYN : ∀ᵐ x ∂μ, 0 ≤ Y x := (gaussianProbeTrace_ae_pos hp τ₀ hτ₀ htτ₀).mono fun _ hx ↦ hx.le
  have hZN : ∀ᵐ x ∂μ, 0 ≤ Z x := (gaussianProbeTrace_ae_pos hp τb hτb htτb).mono fun _ hx ↦ hx.le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hMoment (T : Matrix I I ℂ) (hT : T.PosSemidef) (htrace : T.trace = 1)
      (s : ℝ) (hs : s ≤ 0 ∨ 1 ≤ s) (hs' : 0 < (p : ℝ) + s) :
      (∫⁻ x, ENNReal.ofReal (gaussianProbeTrace T x ^ s) ∂μ) ≤ bornGammaMeanMoment p s :=
    gaussianProbeTrace_rpow_lintegral_le_gamma (zero_lt_one.trans hp) T hT htrace hs hs'
  let term (s : ℝ) :=
    bornGammaMeanMoment p s ^ (1 / 6 : ℝ) *
      bornGammaMeanMoment p 6 ^ (1 / 6 : ℝ) * bornGammaMeanMoment p (-(3 / 2)) ^ (2 / 3 : ℝ)
  have hPow (s : ℝ) (hs : s * 6 = 1 ∨ s * 6 = -1) :
      (∫⁻ x, ENNReal.ofReal (X x ^ s * (Y x / Z x)) ∂μ) ≤ term (s * 6) := by
    have hA : s * 6 ≤ 0 ∨ 1 ≤ s * 6 := by rcases hs with hs | hs <;> simp [hs]
    have hB : 0 < (p : ℝ) + s * 6 := by rcases hs with hs | hs <;> linarith
    have hK₁ : (∫⁻ x, ENNReal.ofReal (X x ^ (-((-s) * 6))) ∂μ) ≤
        bornGammaMeanMoment p (s * 6) := by
      simpa only [neg_mul, neg_neg] using hMoment τ hτ htτ (s * 6) hA hB
    have hK₀ : (∫⁻ x, ENNReal.ofReal (Y x ^ (1 * 6 : ℝ)) ∂μ) ≤
        bornGammaMeanMoment p 6 := by
      simpa only [one_mul] using hMoment τ₀ hτ₀ htτ₀ 6 (Or.inr (by norm_num)) (by linarith)
    have hK : (∫⁻ x, ENNReal.ofReal (Z x ^ (-(1 * (3 / 2 : ℝ)))) ∂μ) ≤
        bornGammaMeanMoment p (-(3 / 2)) := by
      simpa only [one_mul] using hMoment τb hτb htτb (-(3 / 2)) (Or.inl (by norm_num)) (by linarith)
    simpa only [term, neg_neg, Real.rpow_one, show (6 : ℝ)⁻¹ = 1 / 6 by norm_num,
      show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] using
      bornTilt_threeFactor_lintegral_le μ X Y Z hX hY hZ hXN hYN hZN (-s) 1
        (a := 6) (b := 6) (g := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK₁ hK₀ hK
  have hMeas (s : ℝ) : Measurable (fun x ↦ X x ^ s * (Y x / Z x)) := by fun_prop
  have hNN (s : ℝ) : ∀ᵐ x ∂μ, 0 ≤ X x ^ s * (Y x / Z x) := by
    filter_upwards [hXN, hYN, hZN] with x hx hy hz
    exact mul_nonneg (Real.rpow_nonneg hx _) (div_nonneg hy hz)
  have hLe : ∀ᵐ x ∂μ, |Real.log (X x)| ^ t * (Y x / Z x) ≤
      (6 * t) ^ t * (X x ^ (1 / 6 : ℝ) * (Y x / Z x) + X x ^ (-(1 / 6 : ℝ)) * (Y x / Z x)) := by
    filter_upwards [hXN, hYN, hZN] with x hx hy hz
    have h := mul_le_mul_of_nonneg_right (abs_log_rpow_le_scaled_rpow hx ht (by norm_num : 0 < (1 / 6 : ℝ)))
      (div_nonneg hy hz)
    rw [show t / (1 / 6 : ℝ) = 6 * t by ring, mul_assoc, add_mul] at h
    exact h
  refine (lintegral_ofReal_le_scaled_sum μ _ _ _ (by positivity)
    (hMeas _) (hMeas _) (hNN _) (hNN _) hLe).trans ?_
  have hPos := hPow (1 / 6) (Or.inl (by norm_num))
  have hNeg := hPow (-(1 / 6)) (Or.inr (by norm_num))
  simp only [show (1 / 6 : ℝ) * 6 = 1 by norm_num, show (-(1 / 6 : ℝ)) * 6 = -1 by norm_num] at hPos hNeg
  exact mul_le_mul_of_nonneg_left (add_le_add hPos hNeg) zero_le

/-- The weighted integrand is integrable and its expectation has the same
uniform Gamma bound as its extended expectation. -/
theorem gaussianProbeTrace_bornTilt_abs_log_moment (hp : 1 < p) (ht : 0 < t)
    (τ τ₀ τb : Matrix I I ℂ) (hτ : τ.PosSemidef) (htτ : τ.trace = 1)
    (hτ₀ : τ₀.PosSemidef) (htτ₀ : τ₀.trace = 1) (hτb : τb.PosSemidef) (htτb : τb.trace = 1) :
    let f := fun x : Sample (Fin p × I) ↦ |Real.log (gaussianProbeTrace τ x)| ^ t *
      (gaussianProbeTrace τ₀ x / gaussianProbeTrace τb x)
    Integrable f (law (Fin p × I)) ∧ (∫ x, f x ∂law (Fin p × I)) ≤ (bornTiltLogMomentBound p t).toReal := by
  intro f
  have hNN : ∀ᵐ x : Sample (Fin p × I) ∂law (Fin p × I), 0 ≤ f x := by
    filter_upwards [gaussianProbeTrace_ae_pos hp τ₀ hτ₀ htτ₀, gaussianProbeTrace_ae_pos hp τb hτb htτb] with x hx₀ hxb
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (div_nonneg hx₀.le hxb.le)
  apply integrable_and_integral_le_ofReal_lintegral_le _ hNN (bornTiltLogMomentBound_ne_top p t)
    (gaussianProbeTrace_bornTilt_abs_log_lintegral hp ht τ τ₀ τb hτ htτ hτ₀ htτ₀ hτb htτb)
  unfold f
  simp only [← Real.norm_eq_abs]
  fun_prop

end PEPSProofs.ReadoutBorn
