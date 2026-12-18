import PEPSProofs.DenseBathMixedProbe

/-! Hölder interpolation of the joint moments at a closed site.
Both inverse sixth moments carry the same prefix square. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.MixedProbe

private theorem split {x y z q l : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hq : 0 ≤ q) (hl : 0 ≤ l) (hc : q ≤ 2 * l) :
    ENNReal.ofReal (x ^ (-q) * (y / z) ^ l) =
      ENNReal.ofReal (y ^ 2 * x ^ (-6 : ℝ)) ^ (q / 6) *
      ENNReal.ofReal (y ^ 2 * z ^ (-6 : ℝ)) ^ (l / 6) *
      ENNReal.ofReal (y ^ 2) ^ (l / 2 - q / 6 - l / 6) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow hy.le hz.le, div_eq_mul_inv, ← Real.rpow_neg hz.le,
    Real.mul_rpow (sq_nonneg _) (by positivity), Real.mul_rpow (sq_nonneg _) (by positivity),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hz.le, show -6 * (q / 6) = -q by ring,
    show -6 * (l / 6) = -l by ring]
  have he : (y ^ 2) ^ (q / 6) * (y ^ 2) ^ (l / 6) * (y ^ 2) ^ (l / 2 - q / 6 - l / 6) =
      y ^ l := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      show q / 6 + l / 6 + (l / 2 - q / 6 - l / 6) = l / 2 by ring, ← Real.rpow_two,
      ← Real.rpow_mul hy.le, show 2 * (l / 2) = l by ring]
  rw [← he]
  ring

/-- Weighted geometric mean with unused mass assigned to the constant one.
It also covers a missing target by taking its weight to be zero. -/
theorem interpolate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g h : Ω → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c ≤ 1) :
    (∫⁻ x, f x ^ a * g x ^ b * h x ^ c ∂μ) ≤
      (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b * (∫⁻ x, h x ∂μ) ^ c := by
  let F : Fin 4 → Ω → ℝ≥0∞ := ![f, g, h, fun _ ↦ 1]
  let w : Fin 4 → ℝ := ![a, b, c, 1 - (a + b + c)]
  have hm (i : Fin 4) : AEMeasurable (F i) μ := by
    fin_cases i
    · exact hf.aemeasurable
    · exact hg.aemeasurable
    · exact hh.aemeasurable
    · exact aemeasurable_const
  have hw : ∑ i : Fin 4, w i = 1 := by simp [w, Fin.sum_univ_four]
  have hnn (i : Fin 4) : 0 ≤ w i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact sub_nonneg.mpr habc
  have h' := ENNReal.lintegral_prod_norm_pow_le Finset.univ (f := F)
    (fun i _ ↦ hm i) hw (fun i _ ↦ hnn i)
  simpa [F, w, Fin.prod_univ_four] using h'

/-- Joint Hölder estimate. The factor `P` for the numerator is charged
only to power `l/2`, independently of the split between denominators. -/
theorem holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y Z : Ω → ℝ) (mX : Measurable X) (mY : Measurable Y) (mZ : Measurable Z)
    (hX : ∀ᵐ x ∂μ, 0 < X x) (hY : ∀ᵐ x ∂μ, 0 < Y x) (hZ : ∀ᵐ x ∂μ, 0 < Z x)
    {q l : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (hc : q ≤ 2 * l) (hl₂ : l ≤ 2)
    {P A C : ℝ≥0∞}
    (hA : (∫⁻ x, ENNReal.ofReal (Y x ^ 2 * X x ^ (-6 : ℝ)) ∂μ) ≤ P * A)
    (hC : (∫⁻ x, ENNReal.ofReal (Y x ^ 2 * Z x ^ (-6 : ℝ)) ∂μ) ≤ P * C)
    (hP : (∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂μ) ≤ P) :
    (∫⁻ x, ENNReal.ofReal (X x ^ (-q) * (Y x / Z x) ^ l) ∂μ) ≤
      A ^ (q / 6) * P ^ (l / 2) * C ^ (l / 6) := by
  let f (x : Ω) := ENNReal.ofReal (Y x ^ 2 * X x ^ (-6 : ℝ))
  let g (x : Ω) := ENNReal.ofReal (Y x ^ 2 * Z x ^ (-6 : ℝ))
  let h (x : Ω) := ENNReal.ofReal (Y x ^ 2)
  have ha : 0 ≤ q / 6 := by positivity
  have hb : 0 ≤ l / 6 := by positivity
  have hr : 0 ≤ l / 2 - q / 6 - l / 6 := by linarith
  have he : q / 6 + l / 6 + (l / 2 - q / 6 - l / 6) = l / 2 := by ring
  have hi := interpolate μ f g h (by unfold f; fun_prop) (by unfold g; fun_prop)
    (by unfold h; fun_prop) ha hb hr (by linarith)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hi.trans ?_)
  · filter_upwards [hX, hY, hZ] with x hx hy hz
    exact split hx hy hz hq hl hc
  refine (mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow hA ha)
    (ENNReal.rpow_le_rpow hC hb)) (ENNReal.rpow_le_rpow hP hr)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb]
  have he' : P ^ (q / 6) * P ^ (l / 6) * P ^ (l / 2 - q / 6 - l / 6) = P ^ (l / 2) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb,
      ← ENNReal.rpow_add_of_nonneg _ _ (add_nonneg ha hb) hr, he]
  rw [← he']
  ac_rfl

open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] {p d : ℕ} [NeZero p]

theorem square (hd : 0 < d) (B : Matrix I I ℂ) (hB : B.PosSemidef) (hb : B.trace = 1)
    (φ : Option (Fin p → ℂ)) (hφ : ∀ v, φ = some v → ∑ j, Complex.normSq (v j) = 1) :
    (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe B φ x ^ 2) ∂law (Fin p × (Fin d × I))) ≤
      ENNReal.ofReal (1 / (d : ℝ) + 1) := by
  obtain ⟨T, hT, ht, e⟩ := represent (d := d) B hB hb φ hφ
  let F (x : Sample (Fin d × (Fin p × I))) := ENNReal.ofReal (gaussianProbeTrace T x ^ 2)
  have hm : Measurable F := by unfold F; fun_prop
  have h : (∫⁻ x, F x ∂law (Fin d × (Fin p × I))) ≤ ENNReal.ofReal (1 / (d : ℝ) + 1) := by
    simpa [F] using mixed hd hT ht hT ht 0
  rw [← (reindexSample_measurePreserving (swapRows (p := p) (d := d) (I := I))).lintegral_comp hm] at h
  simpa only [e] using h

/-- Only the actual inverse-probe shapes need exceed six. For a
traced target both shapes are p * d, even if the prefix is projected. -/
theorem three_of_shape (hd₀ : 0 < d) (hp : 6 < p * d) (T B Z : Matrix I I ℂ)
    (hT : T.PosSemidef) (ht : T.trace = 1) (hB : B.PosSemidef) (hb : B.trace = 1)
    (hZ : Z.PosSemidef) (hz : Z.trace = 1)
    (ψ φ : Option (Fin p → ℂ))
    (he : 6 < bornClosedSiteShape d ψ)
    (hψ : ∀ v, ψ = some v → ∑ j, Complex.normSq (v j) = 1)
    (hφ : ∀ v, φ = some v → ∑ j, Complex.normSq (v j) = 1)
    {q l : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (hc : q ≤ 2 * l) (hl₂ : l ≤ 2) :
    (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe T ψ x ^ (-q) *
      (bornClosedSiteProbe B φ x / bornClosedSiteProbe Z none x) ^ l)
      ∂law (Fin p × (Fin d × I))) ≤
      bornGammaMeanMoment (bornClosedSiteShape d ψ) (-6) ^ (q / 6) *
      ENNReal.ofReal (1 / (d : ℝ) + 1) ^ (l / 2) *
      bornGammaMeanMoment (p * d) (-6) ^ (l / 6) := by
  have hn (v : Fin p → ℂ) (h : none = some v) : ∑ j, Complex.normSq (v j) = 1 := by cases h
  refine holder _ _ _ _ (bornClosedSiteProbe_measurable T ψ hψ)
    (bornClosedSiteProbe_measurable B φ hφ) (bornClosedSiteProbe_measurable Z none hn)
    (bornClosedSiteProbe_ae_pos hd₀ T hT ht ψ hψ)
    (bornClosedSiteProbe_ae_pos hd₀ B hB hb φ hφ)
    (bornClosedSiteProbe_ae_pos hd₀ Z hZ hz none hn) hq hl hc hl₂ ?_ ?_ (square hd₀ B hB hb φ hφ)
  · simpa only [show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num] using
      closed hd₀ hB hb hT ht φ ψ hφ hψ 3 he
  · simpa only [bornClosedSiteShape, show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num] using
      closed hd₀ hB hb hZ hz φ none hφ hn 3 (by simp only [bornClosedSiteShape]; omega)

/-- Closed-site estimate for a target, a prefix and the traced base.
The target and prefix may independently be traced or projected. -/
theorem three (hd : 6 < d) (T B Z : Matrix I I ℂ)
    (hT : T.PosSemidef) (ht : T.trace = 1) (hB : B.PosSemidef) (hb : B.trace = 1)
    (hZ : Z.PosSemidef) (hz : Z.trace = 1)
    (ψ φ : Option (Fin p → ℂ))
    (hψ : ∀ v, ψ = some v → ∑ j, Complex.normSq (v j) = 1)
    (hφ : ∀ v, φ = some v → ∑ j, Complex.normSq (v j) = 1)
    {q l : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (hc : q ≤ 2 * l) (hl₂ : l ≤ 2) :
    (∫⁻ x, ENNReal.ofReal (bornClosedSiteProbe T ψ x ^ (-q) *
      (bornClosedSiteProbe B φ x / bornClosedSiteProbe Z none x) ^ l)
      ∂law (Fin p × (Fin d × I))) ≤
      bornGammaMeanMoment (bornClosedSiteShape d ψ) (-6) ^ (q / 6) *
      ENNReal.ofReal (1 / (d : ℝ) + 1) ^ (l / 2) *
      bornGammaMeanMoment (p * d) (-6) ^ (l / 6) := by
  have hd₀ : 0 < d := by omega
  have hp : d ≤ p * d := Nat.le_mul_of_pos_left d (NeZero.pos p)
  have he : 2 * 3 < bornClosedSiteShape d ψ := by
    cases ψ <;> simp only [bornClosedSiteShape] <;> omega
  exact three_of_shape hd₀ (by omega) T B Z hT ht hB hb hZ hz ψ φ he hψ hφ hq hl hc hl₂

/-- At a skipped target the inverse target factor drops out completely. -/
theorem two (hd : 6 < d) (B Z : Matrix I I ℂ)
    (hB : B.PosSemidef) (hb : B.trace = 1) (hZ : Z.PosSemidef) (hz : Z.trace = 1)
    (φ : Option (Fin p → ℂ)) (hφ : ∀ v, φ = some v → ∑ j, Complex.normSq (v j) = 1)
    {l : ℝ} (hl : 0 ≤ l) (hl₂ : l ≤ 2) :
    (∫⁻ x, ENNReal.ofReal ((bornClosedSiteProbe B φ x / bornClosedSiteProbe Z none x) ^ l)
      ∂law (Fin p × (Fin d × I))) ≤
      ENNReal.ofReal (1 / (d : ℝ) + 1) ^ (l / 2) *
      bornGammaMeanMoment (p * d) (-6) ^ (l / 6) := by
  simpa using three hd B B Z hB hb hB hb hZ hz φ φ hφ hφ (le_refl (0 : ℝ)) hl
    (by positivity) hl₂

end PEPSProofs.ReadoutBorn.MixedProbe
