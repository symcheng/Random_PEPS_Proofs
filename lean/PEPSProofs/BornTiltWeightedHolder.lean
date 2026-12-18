import PEPSProofs.ProjectedFillLaw
import PEPSProofs.ReadoutDeletionSupportIndependence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Localize the exterior tilt and separate the two denominator moments in
the Hölder estimate for a connecting-support term of `ext:prop:tilted`. -/

open MeasureTheory
open scoped BigOperators ENNReal Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The inside and outside coordinates of an actual Gaussian cut factor
under the original graph law. -/
theorem gaussianCut_lintegral_mul_exterior_interior {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ} (C : FrontierFive.Cut G)
    (E : C.gaussianCutOutsideSamples D p → ℝ≥0∞) (T : C.gaussianCutInsideSamples D p → ℝ≥0∞)
    (hE : Measurable E) (hT : Measurable T) :
    (∫⁻ x, E ((C.gaussianCutSplit D p x).1) * T ((C.gaussianCutSplit D p x).2) ∂gaussianGraphLaw G D p) =
      (∫⁻ r, E r ∂C.gaussianCutOutsideLaw D p) * (∫⁻ a, T a ∂C.gaussianCutInsideLaw D p) := by
  exact ((C.gaussianCutSplit_measurePreserving D p).lintegral_comp
    ((hE.comp measurable_fst).mul (hT.comp measurable_snd))).trans
      (lintegral_prod_mul hE.aemeasurable hT.aemeasurable)

/-- The same factorization stated for functions on original tensors.
The inside function and exterior density each keep their original marginal. -/
theorem gaussianGraph_lintegral_mul_exterior_interior {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ} (W : Finset V)
    (E T : gaussianGraphSamples G D p → ℝ≥0∞) (hE : Measurable E) (hT : Measurable T)
    (hExterior : ∀ x y, (∀ v ∉ W, x v = y v) → E x = E y)
    (hInterior : ∀ x y, (∀ v ∈ W, x v = y v) → T x = T y) :
    (∫⁻ x, E x * T x ∂gaussianGraphLaw G D p) =
      (∫⁻ x, E x ∂gaussianGraphLaw G D p) * (∫⁻ x, T x ∂gaussianGraphLaw G D p) := by
  have h := readout_lintegral_mul_of_disjoint_sites (gaussianGraphSiteLaw G D p) W T E hT hE hInterior hExterior
  exact (lintegral_congr (fun x ↦ mul_comm (E x) (T x))).trans (h.trans (mul_comm _ _))

/-- Use the exterior weight as the density of the measure in Hölder's
inequality. The two inverse denominator factors are estimated separately. -/
theorem bornExterior_weighted_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E T X Y Θ : Ω → ℝ≥0∞) (hE : Measurable E) (hT : Measurable T)
    (hX : Measurable X) (hY : Measurable Y) (hΘ : Measurable Θ) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    (∫⁻ x, E x * (T x ^ s * (X x * Y x) ^ s * Θ x) ∂μ) ≤
      (∫⁻ x, E x * T x ^ (2 : ℝ) ∂μ) ^ (s / 2) *
      (∫⁻ x, E x * (X x ^ (2 * s * l) * Θ x ^ l) ∂μ) ^ (1 / (2 * l)) *
      (∫⁻ x, E x * (Y x ^ (2 * s * l) * Θ x ^ l) ∂μ) ^ (1 / (2 * l)) := by
  intro l
  let ν := μ.withDensity E
  let t : ℝ := 1 / (2 * l)
  have hden : 0 < 2 - s := by linarith
  have hl : 0 < l := div_pos (by norm_num) hden
  have ht : 0 ≤ t := div_nonneg zero_le_one (mul_nonneg (by norm_num) hl.le)
  have hlHalf : l * t = 1 / 2 := by
    dsimp only [t]
    field_simp [hl.ne']
  have hxExponent : (2 * s * l) * t = s := by
    rw [mul_assoc, hlHalf]
    ring
  have hWeights : s / 2 + t + t = 1 := by
    dsimp only [t, l]
    field_simp [hden.ne']
    ring
  let F (x : Ω) := T x ^ (2 : ℝ)
  let A (x : Ω) := X x ^ (2 * s * l) * Θ x ^ l
  let B (x : Ω) := Y x ^ (2 * s * l) * Θ x ^ l
  have hF : Measurable F := hT.pow_const _
  have hA : Measurable A := (hX.pow_const _).mul (hΘ.pow_const _)
  have hB : Measurable B := (hY.pow_const _).mul (hΘ.pow_const _)
  let f : Fin 3 → Ω → ℝ≥0∞ := ![F, A, B]
  let w : Fin 3 → ℝ := ![s / 2, t, t]
  have hm (i : Fin 3) : AEMeasurable (f i) ν := by
    fin_cases i
    · exact hF.aemeasurable
    · exact hA.aemeasurable
    · exact hB.aemeasurable
  have hw (i : Fin 3) : 0 ≤ w i := by
    fin_cases i
    · exact div_nonneg hs.le (by norm_num)
    · exact ht
    · exact ht
  have holder := ENNReal.lintegral_prod_norm_pow_le Finset.univ (μ := ν) (f := f)
    (fun i _ ↦ hm i) (p := w) (by simpa [w, Fin.sum_univ_three, add_assoc] using hWeights) (fun i _ ↦ hw i)
  have hHolder : (∫⁻ x, F x ^ (s / 2) * A x ^ t * B x ^ t ∂ν) ≤
      (∫⁻ x, F x ∂ν) ^ (s / 2) * (∫⁻ x, A x ∂ν) ^ t * (∫⁻ x, B x ∂ν) ^ t := by
    simpa [f, w, Fin.prod_univ_three, mul_assoc] using holder
  have hΘ' (z : ℝ≥0∞) : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  have hPoint (x : Ω) : F x ^ (s / 2) * A x ^ t * B x ^ t = T x ^ s * (X x * Y x) ^ s * Θ x := by
    dsimp only [F, A, B]
    have hTExponent : (2 : ℝ) * (s / 2) = s := by ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht, ENNReal.mul_rpow_of_nonneg _ _ ht,
      ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    simp only [← ENNReal.rpow_mul, hTExponent, hxExponent, hlHalf]
    calc
      _ = T x ^ s * (X x ^ s * Y x ^ s) * (Θ x ^ (1 / 2 : ℝ) * Θ x ^ (1 / 2 : ℝ)) := by ac_rfl
      _ = _ := by rw [hΘ']
  have hDen {g : Ω → ℝ≥0∞} (hg : Measurable g) : (∫⁻ x, g x ∂ν) = ∫⁻ x, E x * g x ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hE hg
  have hProd : Measurable (fun x ↦ T x ^ s * (X x * Y x) ^ s * Θ x) :=
    ((hT.pow_const s).mul ((hX.mul hY).pow_const s)).mul hΘ
  simp only [hPoint, hDen hProd, hDen hF, hDen hA, hDen hB] at hHolder
  exact hHolder

/-- After the exterior tilt is normalized, the activity factor in Hölder's
bound is its original second moment, without the exterior density. -/
theorem gaussianGraph_bornExterior_weighted_holder {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ} (W : Finset V)
    (E T X Y Θ : gaussianGraphSamples G D p → ℝ≥0∞) (hE : Measurable E) (hT : Measurable T)
    (hX : Measurable X) (hY : Measurable Y) (hΘ : Measurable Θ)
    (hExterior : ∀ x y, (∀ v ∉ W, x v = y v) → E x = E y)
    (hInterior : ∀ x y, (∀ v ∈ W, x v = y v) → T x = T y)
    (hMass : (∫⁻ x, E x ∂gaussianGraphLaw G D p) = 1) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    let l := 2 / (2 - s)
    let μ := gaussianGraphLaw G D p
    (∫⁻ x, E x * (T x ^ s * (X x * Y x) ^ s * Θ x) ∂μ) ≤
      (∫⁻ x, T x ^ (2 : ℝ) ∂μ) ^ (s / 2) *
      (∫⁻ x, E x * (X x ^ (2 * s * l) * Θ x ^ l) ∂μ) ^ (1 / (2 * l)) *
      (∫⁻ x, E x * (Y x ^ (2 * s * l) * Θ x ^ l) ∂μ) ^ (1 / (2 * l)) := by
  intro l μ
  have hIndep := gaussianGraph_lintegral_mul_exterior_interior W E (fun x ↦ T x ^ (2 : ℝ)) hE
    (hT.pow_const _) hExterior (fun x y h ↦ congrArg (fun z ↦ z ^ (2 : ℝ)) (hInterior x y h))
  have h := bornExterior_weighted_holder μ E T X Y Θ hE hT hX hY hΘ hs hs₁
  dsimp only at h
  rw [hIndep, hMass, one_mul] at h
  exact h

end PEPSProofs.ReadoutBorn
