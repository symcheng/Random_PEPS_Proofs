import PEPSProofs.BornClosedProbeMoments
import PEPSProofs.ProjectedFillLaw
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Three-factor Hölder for the local contribution to the Born tilt. The
target, prefix, and traced contractions can all probe the same fresh draw. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem lintegral_three_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f₁ f₀ f : Ω → ℝ≥0∞) (h₁ : AEMeasurable f₁ μ) (h₀ : AEMeasurable f₀ μ) (hf : AEMeasurable f μ)
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (habg : a⁻¹ + b⁻¹ + g⁻¹ = 1) :
    (∫⁻ x, f₁ x * f₀ x * f x ∂μ) ≤
      (∫⁻ x, f₁ x ^ a ∂μ) ^ a⁻¹ * (∫⁻ x, f₀ x ^ b ∂μ) ^ b⁻¹ * (∫⁻ x, f x ^ g ∂μ) ^ g⁻¹ := by
  let f' : Fin 3 → Ω → ℝ≥0∞ := ![fun x ↦ f₁ x ^ a, fun x ↦ f₀ x ^ b, fun x ↦ f x ^ g]
  let p : Fin 3 → ℝ := ![a⁻¹, b⁻¹, g⁻¹]
  have hm (i : Fin 3) : AEMeasurable (f' i) μ := by
    fin_cases i
    · exact h₁.pow_const _
    · exact h₀.pow_const _
    · exact hf.pow_const _
  have hp : ∑ i : Fin 3, p i = 1 := by simpa [p, Fin.sum_univ_three, add_assoc] using habg
  have hnn (i : Fin 3) : 0 ≤ p i := by
    fin_cases i
    · exact inv_nonneg.mpr ha.le
    · exact inv_nonneg.mpr hb.le
    · exact inv_nonneg.mpr hg.le
  have h := ENNReal.lintegral_prod_norm_pow_le Finset.univ (f := f')
    (fun i _ ↦ hm i) hp (fun i _ ↦ hnn i)
  simpa [f', p, Fin.prod_univ_three, ← ENNReal.rpow_mul, ha.ne', hb.ne', hg.ne', mul_assoc] using h

private theorem lintegral_two_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f₀ f : Ω → ℝ≥0∞) (h₀ : AEMeasurable f₀ μ) (hf : AEMeasurable f μ)
    {b g : ℝ} (hb : 0 < b) (hg : 0 < g) (hbg : b⁻¹ + g⁻¹ = 1) :
    (∫⁻ x, f₀ x * f x ∂μ) ≤ (∫⁻ x, f₀ x ^ b ∂μ) ^ b⁻¹ * (∫⁻ x, f x ^ g ∂μ) ^ g⁻¹ := by
  have h := ENNReal.lintegral_mul_norm_pow_le (h₀.pow_const b) (hf.pow_const g)
    (inv_nonneg.mpr hb.le) (inv_nonneg.mpr hg.le) hbg
  simpa [← ENNReal.rpow_mul, hb.ne', hg.ne'] using h

private theorem tilt_power_lintegral_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (hF : ∀ᵐ x ∂μ, 0 ≤ F x) (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (F x ^ s) ^ a ∂μ) = (∫⁻ x, ENNReal.ofReal (F x ^ (s * a)) ∂μ) := by
  apply lintegral_congr_ae
  filter_upwards [hF] with x hx
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) ha, ← Real.rpow_mul hx]

private theorem tilt_ratio_power {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal ((x / y) ^ s) = ENNReal.ofReal (x ^ s) * ENNReal.ofReal (y ^ (-s)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx _), Real.div_rpow hx hy, Real.rpow_neg hy, div_eq_mul_inv]

/-- The three local factors are estimated by their own marginal moments,
with all three functions evaluated on the same argument. -/
theorem bornTilt_threeFactor_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R₁ R₀ R : Ω → ℝ) (m₁ : Measurable R₁) (m₀ : Measurable R₀) (mR : Measurable R)
    (h₁ : ∀ᵐ x ∂μ, 0 ≤ R₁ x) (h₀ : ∀ᵐ x ∂μ, 0 ≤ R₀ x) (hR : ∀ᵐ x ∂μ, 0 ≤ R x)
    (q l : ℝ) {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (habg : a⁻¹ + b⁻¹ + g⁻¹ = 1)
    {K₁ K₀ K : ℝ≥0∞} (hK₁ : (∫⁻ x, ENNReal.ofReal (R₁ x ^ (-(q * a))) ∂μ) ≤ K₁)
    (hK₀ : (∫⁻ x, ENNReal.ofReal (R₀ x ^ (l * b)) ∂μ) ≤ K₀)
    (hK : (∫⁻ x, ENNReal.ofReal (R x ^ (-(l * g))) ∂μ) ≤ K) :
    (∫⁻ x, ENNReal.ofReal (R₁ x ^ (-q) * (R₀ x / R x) ^ l) ∂μ) ≤
      K₁ ^ a⁻¹ * K₀ ^ b⁻¹ * K ^ g⁻¹ := by
  let f₁ (x : Ω) := ENNReal.ofReal (R₁ x ^ (-q))
  let f₀ (x : Ω) := ENNReal.ofReal (R₀ x ^ l)
  let f (x : Ω) := ENNReal.ofReal (R x ^ (-l))
  have hEq : (fun x ↦ ENNReal.ofReal (R₁ x ^ (-q) * (R₀ x / R x) ^ l)) =ᵐ[μ]
      (fun x ↦ f₁ x * f₀ x * f x) := by
    filter_upwards [h₁, h₀, hR] with x hx₁ hx₀ hxR
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx₁ _), tilt_ratio_power hx₀ hxR]
    exact (mul_assoc _ _ _).symm
  have h := lintegral_three_holder μ f₁ f₀ f ((m₁.pow_const _).ennreal_ofReal.aemeasurable)
    ((m₀.pow_const _).ennreal_ofReal.aemeasurable) ((mR.pow_const _).ennreal_ofReal.aemeasurable)
    ha hb hg habg
  rw [lintegral_congr_ae hEq]
  refine h.trans ?_
  dsimp only [f₁, f₀, f]
  rw [tilt_power_lintegral_eq μ R₁ h₁ _ ha.le, tilt_power_lintegral_eq μ R₀ h₀ _ hb.le,
    tilt_power_lintegral_eq μ R hR _ hg.le, neg_mul, neg_mul]
  exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow hK₁ (inv_nonneg.mpr ha.le))
    (ENNReal.rpow_le_rpow hK₀ (inv_nonneg.mpr hb.le))) (ENNReal.rpow_le_rpow hK (inv_nonneg.mpr hg.le))

/-- When the target factor is absent, only the two tilt ratios are needed.
In particular this is the root estimate of the breadth-first ordering. -/
theorem bornTilt_twoFactor_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R₀ R : Ω → ℝ) (m₀ : Measurable R₀) (mR : Measurable R)
    (h₀ : ∀ᵐ x ∂μ, 0 ≤ R₀ x) (hR : ∀ᵐ x ∂μ, 0 ≤ R x)
    (l : ℝ) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) (hbg : b⁻¹ + g⁻¹ = 1)
    {K₀ K : ℝ≥0∞} (hK₀ : (∫⁻ x, ENNReal.ofReal (R₀ x ^ (l * b)) ∂μ) ≤ K₀)
    (hK : (∫⁻ x, ENNReal.ofReal (R x ^ (-(l * g))) ∂μ) ≤ K) :
    (∫⁻ x, ENNReal.ofReal ((R₀ x / R x) ^ l) ∂μ) ≤ K₀ ^ b⁻¹ * K ^ g⁻¹ := by
  let f₀ (x : Ω) := ENNReal.ofReal (R₀ x ^ l)
  let f (x : Ω) := ENNReal.ofReal (R x ^ (-l))
  have hEq : (fun x ↦ ENNReal.ofReal ((R₀ x / R x) ^ l)) =ᵐ[μ] (fun x ↦ f₀ x * f x) := by
    filter_upwards [h₀, hR] with x hx₀ hxR
    exact tilt_ratio_power hx₀ hxR
  rw [lintegral_congr_ae hEq]
  refine (lintegral_two_holder μ f₀ f ((m₀.pow_const _).ennreal_ofReal.aemeasurable)
    ((mR.pow_const _).ennreal_ofReal.aemeasurable) hb hg hbg).trans ?_
  dsimp only [f₀, f]
  rw [tilt_power_lintegral_eq μ R₀ h₀ _ hb.le, tilt_power_lintegral_eq μ R hR _ hg.le, neg_mul]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hK₀ (inv_nonneg.mpr hb.le))
    (ENNReal.rpow_le_rpow hK (inv_nonneg.mpr hg.le))

/-- Signed moment of a unit-mean Gamma variable of integer shape `n`. -/
def bornGammaMeanMoment (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.Gamma ((n : ℝ) + s) / ((n : ℝ) ^ s * Real.Gamma n))

/-- A closed register contributes one copy of the active physical row count
per closed label. A projected site has just one active row. -/
def bornClosedSiteShape {p : ℕ} (d : ℕ) (φ : Option (Fin p → ℂ)) : ℕ :=
  match φ with
  | none => p * d
  | some _ => d

/-- Evaluate a closed-cavity readout on the original draw, either with all
physical rows or with their contraction against a fixed physical vector. -/
def bornClosedSiteProbe {I : Type*} [Fintype I] {p d : ℕ} (τ : Matrix I I ℂ)
    (φ : Option (Fin p → ℂ)) (x : Sample (Fin p × (Fin d × I))) : ℝ :=
  match φ with
  | none => gaussianProbeTrace (closedDensity τ d) x
  | some ψ => gaussianProbeTrace (closedDensity τ d) (gaussianCollapsePhysical ψ x)

theorem bornClosedSiteProbe_measurable {I : Type*} [Fintype I] {p d : ℕ} [NeZero p]
    (τ : Matrix I I ℂ) (φ : Option (Fin p → ℂ))
    (hφ : ∀ ψ, φ = some ψ → ∑ j, Complex.normSq (ψ j) = 1) :
    Measurable (bornClosedSiteProbe (d := d) τ φ) := by
  cases φ with
  | none => exact measurable_gaussianProbeTrace _
  | some ψ =>
    exact (measurable_gaussianProbeTrace _).comp
      (gaussianCollapsePhysical_measurePreserving ψ (hφ ψ rfl)).measurable

private theorem gaussianProbe_closedDensity_ae_pos {I : Type*} [Fintype I] [DecidableEq I] {p d : ℕ}
    (hpd : 0 < p * d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1) :
    ∀ᵐ x ∂law (Fin p × (Fin d × I)), 0 < gaussianProbeTrace (closedDensity τ d) x := by
  simp_rw [gaussianProbeTrace_closedDensity]
  let e : (Fin p × (Fin d × I)) ≃ Fin (p * d) × I :=
    (Equiv.prodAssoc (Fin p) (Fin d) I).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl I))
  exact (reindexSample_measurePreserving e).quasiMeasurePreserving.ae
    (gaussianProbeTrace_ae_pos_of_pos hpd τ hτ ht)

theorem bornClosedSiteProbe_ae_pos {I : Type*} [Fintype I] [DecidableEq I] {p d : ℕ} [NeZero p]
    (hd : 0 < d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (φ : Option (Fin p → ℂ)) (hφ : ∀ ψ, φ = some ψ → ∑ j, Complex.normSq (ψ j) = 1) :
    ∀ᵐ x ∂law (Fin p × (Fin d × I)), 0 < bornClosedSiteProbe τ φ x := by
  cases φ with
  | none => exact gaussianProbe_closedDensity_ae_pos (Nat.mul_pos (NeZero.pos p) hd) τ hτ ht
  | some ψ =>
    exact (gaussianCollapsePhysical_measurePreserving ψ (hφ ψ rfl)).quasiMeasurePreserving.ae
      (gaussianProbe_closedDensity_ae_pos (by simpa using hd : 0 < 1 * d) τ hτ ht)

/-- Signed moments have the traced shape `p*d` and the projected shape `d`,
uniformly in the prescribed unit vector and in the trace-one cavity. -/
theorem bornClosedSiteProbe_rpow_lintegral_le_gamma {I : Type*} [Fintype I] [DecidableEq I]
    {p d : ℕ} [NeZero p] (hd : 0 < d) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (φ : Option (Fin p → ℂ)) (hφ : ∀ ψ, φ = some ψ → ∑ j, Complex.normSq (ψ j) = 1)
    {s : ℝ} (hc : s ≤ 0 ∨ 1 ≤ s) (hs : 0 < (bornClosedSiteShape d φ : ℝ) + s) :
    (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe τ φ x ^ s) ∂law (Fin p × (Fin d × I))) ≤
      bornGammaMeanMoment (bornClosedSiteShape d φ) s := by
  cases φ with
  | none =>
    exact gaussianProbeTrace_closedDensity_rpow_lintegral_le_gamma (Nat.mul_pos (NeZero.pos p) hd) τ hτ ht hc hs
  | some ψ =>
    have he := gaussianCollapsePhysical_measurePreserving (ι := Fin d × I) ψ (hφ ψ rfl)
    let f (z : Sample (Fin 1 × (Fin d × I))) := ENNReal.ofReal (gaussianProbeTrace (closedDensity τ d) z ^ s)
    have hm : Measurable f := ((measurable_gaussianProbeTrace _).pow_const _).ennreal_ofReal
    change (∫⁻ x, f (gaussianCollapsePhysical ψ x) ∂law (Fin p × (Fin d × I))) ≤ _
    rw [he.lintegral_comp hm]
    simpa only [f, bornClosedSiteShape, bornGammaMeanMoment, one_mul] using
      gaussianProbeTrace_closedDensity_rpow_lintegral_le_gamma
        (by simpa using hd : 0 < 1 * d) τ hτ ht hc (by simpa only [bornClosedSiteShape, one_mul] using hs)

/-- At a nonroot removal step, the three Gamma bounds and Hölder give the
local coefficient with no independence between the three readouts. -/
theorem bornClosedSite_threeFactor_lintegral_le_gamma {I : Type*} [Fintype I] [DecidableEq I]
    {p d : ℕ} [NeZero p] (hd : 0 < d) (τ₁ τ₀ τ : Matrix I I ℂ)
    (hτ₁ : τ₁.PosSemidef) (ht₁ : τ₁.trace = 1) (hτ₀ : τ₀.PosSemidef) (ht₀ : τ₀.trace = 1)
    (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (φ₁ φ₀ : Option (Fin p → ℂ)) (hφ₁ : ∀ ψ, φ₁ = some ψ → ∑ j, Complex.normSq (ψ j) = 1)
    (hφ₀ : ∀ ψ, φ₀ = some ψ → ∑ j, Complex.normSq (ψ j) = 1)
    {q l a b g : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (habg : a⁻¹ + b⁻¹ + g⁻¹ = 1) (hlb : 1 ≤ l * b)
    (h₁ : q * a < (bornClosedSiteShape d φ₁ : ℝ)) (hR : l * g < ((p * d : ℕ) : ℝ)) :
    (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe τ₁ φ₁ x ^ (-q) *
        (bornClosedSiteProbe τ₀ φ₀ x / bornClosedSiteProbe τ (none : Option (Fin p → ℂ)) x) ^ l)
      ∂law (Fin p × (Fin d × I))) ≤
      bornGammaMeanMoment (bornClosedSiteShape d φ₁) (-(q * a)) ^ a⁻¹ *
      bornGammaMeanMoment (bornClosedSiteShape d φ₀) (l * b) ^ b⁻¹ *
      bornGammaMeanMoment (p * d : ℕ) (-(l * g)) ^ g⁻¹ := by
  let hnone (ψ : Fin p → ℂ) (h : (none : Option (Fin p → ℂ)) = some ψ) : ∑ j, Complex.normSq (ψ j) = 1 :=
    by cases h
  refine bornTilt_threeFactor_lintegral_le _ _ _ _ (bornClosedSiteProbe_measurable τ₁ φ₁ hφ₁)
    (bornClosedSiteProbe_measurable τ₀ φ₀ hφ₀) (bornClosedSiteProbe_measurable τ none hnone)
    ((bornClosedSiteProbe_ae_pos hd τ₁ hτ₁ ht₁ φ₁ hφ₁).mono fun _ hx ↦ hx.le)
    ((bornClosedSiteProbe_ae_pos hd τ₀ hτ₀ ht₀ φ₀ hφ₀).mono fun _ hx ↦ hx.le)
    ((bornClosedSiteProbe_ae_pos hd τ hτ ht none hnone).mono fun _ hx ↦ hx.le) q l ha hb hg habg ?_ ?_ ?_
  · exact bornClosedSiteProbe_rpow_lintegral_le_gamma hd τ₁ hτ₁ ht₁ φ₁ hφ₁
      (Or.inl (neg_nonpos.mpr (mul_nonneg hq ha.le))) (by linarith)
  · exact bornClosedSiteProbe_rpow_lintegral_le_gamma hd τ₀ hτ₀ ht₀ φ₀ hφ₀ (Or.inr hlb) (by positivity)
  · exact bornClosedSiteProbe_rpow_lintegral_le_gamma hd τ hτ ht none hnone
      (Or.inl (neg_nonpos.mpr (mul_nonneg hl hg.le))) (by simpa [bornClosedSiteShape, ← sub_eq_add_neg] using sub_pos.mpr hR)

/-- If no target is inserted, use the two moments of the tilt ratio. -/
theorem bornClosedSite_twoFactor_lintegral_le_gamma {I : Type*} [Fintype I] [DecidableEq I]
    {p d : ℕ} [NeZero p] (hd : 0 < d) (τ₀ τ : Matrix I I ℂ)
    (hτ₀ : τ₀.PosSemidef) (ht₀ : τ₀.trace = 1) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (φ₀ : Option (Fin p → ℂ)) (hφ₀ : ∀ ψ, φ₀ = some ψ → ∑ j, Complex.normSq (ψ j) = 1)
    {l b g : ℝ} (hl : 0 ≤ l) (hb : 0 < b) (hg : 0 < g) (hbg : b⁻¹ + g⁻¹ = 1)
    (hlb : 1 ≤ l * b) (hR : l * g < ((p * d : ℕ) : ℝ)) :
    (∫⁻ x, ENNReal.ofReal ((bornClosedSiteProbe τ₀ φ₀ x /
        bornClosedSiteProbe τ (none : Option (Fin p → ℂ)) x) ^ l) ∂law (Fin p × (Fin d × I))) ≤
      bornGammaMeanMoment (bornClosedSiteShape d φ₀) (l * b) ^ b⁻¹ *
        bornGammaMeanMoment (p * d : ℕ) (-(l * g)) ^ g⁻¹ := by
  let hnone (ψ : Fin p → ℂ) (h : (none : Option (Fin p → ℂ)) = some ψ) : ∑ j, Complex.normSq (ψ j) = 1 :=
    by cases h
  refine bornTilt_twoFactor_lintegral_le _ _ _ (bornClosedSiteProbe_measurable τ₀ φ₀ hφ₀)
    (bornClosedSiteProbe_measurable τ none hnone)
    ((bornClosedSiteProbe_ae_pos hd τ₀ hτ₀ ht₀ φ₀ hφ₀).mono fun _ hx ↦ hx.le)
    ((bornClosedSiteProbe_ae_pos hd τ hτ ht none hnone).mono fun _ hx ↦ hx.le) l hb hg hbg ?_ ?_
  · exact bornClosedSiteProbe_rpow_lintegral_le_gamma hd τ₀ hτ₀ ht₀ φ₀ hφ₀ (Or.inr hlb) (by positivity)
  · exact bornClosedSiteProbe_rpow_lintegral_le_gamma hd τ hτ ht none hnone
      (Or.inl (neg_nonpos.mpr (mul_nonneg hl hg.le)))
      (by simpa [bornClosedSiteShape, ← sub_eq_add_neg] using sub_pos.mpr hR)

/-- At the root the closed register has one label, giving Gamma shape `p`
for the traced denominator. -/
theorem bornRoot_twoFactor_lintegral_le_gamma {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [NeZero p] (τ₀ τ : Matrix I I ℂ)
    (hτ₀ : τ₀.PosSemidef) (ht₀ : τ₀.trace = 1) (hτ : τ.PosSemidef) (ht : τ.trace = 1)
    (φ₀ : Option (Fin p → ℂ)) (hφ₀ : ∀ ψ, φ₀ = some ψ → ∑ j, Complex.normSq (ψ j) = 1)
    {l b g : ℝ} (hl : 0 ≤ l) (hb : 0 < b) (hg : 0 < g) (hbg : b⁻¹ + g⁻¹ = 1)
    (hlb : 1 ≤ l * b) (hR : l * g < (p : ℝ)) :
    (∫⁻ x, ENNReal.ofReal ((bornClosedSiteProbe τ₀ φ₀ x /
        bornClosedSiteProbe τ (none : Option (Fin p → ℂ)) x) ^ l) ∂law (Fin p × (Fin 1 × I))) ≤
      bornGammaMeanMoment (bornClosedSiteShape 1 φ₀) (l * b) ^ b⁻¹ * bornGammaMeanMoment p (-(l * g)) ^ g⁻¹ := by
  simpa only [mul_one] using
    bornClosedSite_twoFactor_lintegral_le_gamma (d := 1) zero_lt_one τ₀ τ hτ₀ ht₀ hτ ht φ₀ hφ₀
      hl hb hg hbg hlb (by simpa only [mul_one] using hR)

end PEPSProofs.ReadoutBorn
