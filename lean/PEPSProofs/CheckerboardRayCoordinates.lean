import PEPSProofs.CheckerboardRayMass

/-! Positive Laplace coordinates as a total radius and two unit-interval parameters. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private abbrev positiveMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev unitMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

private theorem lintegral_pos_translate (x : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂positiveMeasure) = ∫⁻ t in Ioi x, g (t - x) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) x).restrict_preimage
    (s := Ioi x) measurableSet_Ioi
  have hs : (fun y : ℝ ↦ y + x) ⁻¹' Ioi x = Ioi 0 := by ext y; simp
  rw [hs] at h
  simpa only [add_sub_cancel_right] using h.lintegral_comp (f := fun t ↦ g (t - x)) (by fun_prop)

private theorem lintegral_pos_split_sum {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ∫⁻ y, F (x, y) ∂positiveMeasure ∂positiveMeasure) =
      ∫⁻ t, (∫⁻ x in Ioo 0 t, F (x, t - x)) ∂positiveMeasure := by
  let G (x t : ℝ) : ℝ≥0∞ := if x < t then F (x, t - x) else 0
  have hG : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  calc
    _ = ∫⁻ x, ∫⁻ t, G x t ∂positiveMeasure ∂positiveMeasure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [lintegral_pos_translate x (g := fun y ↦ F (x, y)) (hF.comp (measurable_const.prodMk measurable_id))]
      change _ = ∫⁻ t, (Ioi x).indicator (fun t ↦ F (x, t - x)) t ∂positiveMeasure
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hx.le)]
    _ = ∫⁻ t, ∫⁻ x, G x t ∂positiveMeasure ∂positiveMeasure :=
      lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      change (∫⁻ x, (Iio t).indicator (fun x ↦ F (x, t - x)) x ∂positiveMeasure) = _
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi]

private theorem lintegral_pos_scale {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in Ioo 0 t, g x) = ENNReal.ofReal t * ∫⁻ s, g (t * s) ∂unitMeasure := by
  let f (s : ℝ) := t * s
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hPre : f ⁻¹' Ioo 0 t = Ioo 0 1 := by
    ext s
    change (0 < t * s ∧ t * s < t) ↔ (0 < s ∧ s < 1)
    simpa only [mul_one] using
      (show (0 < t * s ∧ t * s < t * 1) ↔ (0 < s ∧ s < 1) by
        rw [mul_pos_iff_of_pos_left ht, mul_lt_mul_iff_right₀ ht])
  have hMap : Measure.map f unitMeasure = (Measure.map f volume).restrict (Ioo 0 t) := by
    ext s hs
    rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), ← hPre,
      Measure.restrict_apply hs, Measure.map_apply hf (hs.inter measurableSet_Ioo), preimage_inter]
  have hScalar : Measure.map f volume = (ENNReal.ofReal t)⁻¹ • volume := by
    rw [Real.map_volume_mul_left ht.ne', abs_of_pos (inv_pos.mpr ht), ENNReal.ofReal_inv_of_pos ht]
  rw [← lintegral_map hg hf, hMap, hScalar, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]

/-- Positive coordinates `(x,y) = (t*s,t*(1-s))` have Lebesgue density `t`. -/
theorem checkerboard_lintegral_two_ray_coordinates {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), F (x, y)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal t * F (t * s, t * (1 - s)) := by
  rw [lintegral_pos_split_sum hF]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [lintegral_pos_scale ht (g := fun x ↦ F (x, t - x)) (by fun_prop)]
  rw [lintegral_const_mul _ (by fun_prop : Measurable fun s : ℝ ↦ F (t * s, t * (1 - s)))]
  congr 1
  apply lintegral_congr
  intro s
  rw [show t - t * s = t * (1 - s) by ring]

/-- Three positive Laplace coordinates have total radius `t`, fractions
`s`, `(1-s)*u`, `(1-s)*(1-u)`, and Lebesgue density `t²*(1-s)`. -/
theorem checkerboard_lintegral_three_ray_coordinates {F : ℝ × ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ q, F q ∂checkerboardLaplaceTripleMeasure) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ 2 * (1 - s)) * F (t * s, t * (1 - s) * u, t * (1 - s) * (1 - u)) := by
  let G (q : ℝ × ℝ) : ℝ≥0∞ :=
    ∫⁻ u, ENNReal.ofReal q.2 * F (q.1, q.2 * u, q.2 * (1 - u)) ∂unitMeasure
  have hG : Measurable G := by
    dsimp only [G]
    apply Measurable.lintegral_prod_right
    change Measurable (fun qu : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal qu.1.2 * F (qu.1.1, qu.1.2 * qu.2, qu.1.2 * (1 - qu.2)))
    fun_prop
  calc
    _ = ∫⁻ x, ∫⁻ r, G (x, r) ∂positiveMeasure ∂positiveMeasure := by
      change (∫⁻ q, F q ∂positiveMeasure.prod (positiveMeasure.prod positiveMeasure)) = _
      rw [lintegral_prod _ hF.aemeasurable]
      apply lintegral_congr
      intro x
      have hx : Measurable (fun yz : ℝ × ℝ ↦ F (x, yz)) := by fun_prop
      rw [lintegral_prod _ hx.aemeasurable]
      exact checkerboard_lintegral_two_ray_coordinates hx
    _ = ∫⁻ t, ∫⁻ s, ENNReal.ofReal t * G (t * s, t * (1 - s)) ∂unitMeasure ∂positiveMeasure :=
      checkerboard_lintegral_two_ray_coordinates hG
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply lintegral_congr
      intro s
      dsimp only [G]
      rw [← lintegral_const_mul _ (by fun_prop : Measurable (fun u : ℝ ↦
        ENNReal.ofReal (t * (1 - s)) * F (t * s, t * (1 - s) * u, t * (1 - s) * (1 - u))))]
      apply lintegral_congr
      intro u
      rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le]
      congr 2
      ring

set_option maxHeartbeats 600000 in
/-- The three-coordinate transform for a joint kernel, with the two
unit-interval coordinates integrated outside the radial integral. -/
theorem checkerboard_lintegral_three_ray_coordinates_with {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {F : (ℝ × ℝ × ℝ) × Ω → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ pair, F pair ∂checkerboardLaplaceTripleMeasure.prod μ) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ ω, ENNReal.ofReal (t ^ 2 * (1 - s)) *
          F ((t * s, t * (1 - s) * u, t * (1 - s) * (1 - u)), ω) ∂μ := by
  let G (q : ℝ × ℝ × ℝ) := ∫⁻ ω, F (q, ω) ∂μ
  let H (t s u : ℝ) := ∫⁻ ω, ENNReal.ofReal (t ^ 2 * (1 - s)) *
    F ((t * s, t * (1 - s) * u, t * (1 - s) * (1 - u)), ω) ∂μ
  have hG : Measurable G := hF.lintegral_prod_right'
  have hH : Measurable (fun tsu : ℝ × ℝ × ℝ ↦ H tsu.1 tsu.2.1 tsu.2.2) := by
    dsimp only [H]
    apply Measurable.lintegral_prod_right
    change Measurable (fun v : (ℝ × ℝ × ℝ) × Ω ↦
      ENNReal.ofReal (v.1.1 ^ 2 * (1 - v.1.2.1)) * F ((v.1.1 * v.1.2.1,
        v.1.1 * (1 - v.1.2.1) * v.1.2.2, v.1.1 * (1 - v.1.2.1) * (1 - v.1.2.2)), v.2))
    fun_prop
  calc
    _ = ∫⁻ q, G q ∂checkerboardLaplaceTripleMeasure := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ t, ∫⁻ s, ∫⁻ u, H t s u ∂unitMeasure ∂unitMeasure ∂positiveMeasure := by
      rw [checkerboard_lintegral_three_ray_coordinates hG]
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro u
      dsimp only [G, H]
      rw [lintegral_const_mul _ (by fun_prop)]
    _ = ∫⁻ s, ∫⁻ t, ∫⁻ u, H t s u ∂unitMeasure ∂positiveMeasure ∂unitMeasure := by
      have hInner : Measurable (Function.uncurry (fun t s ↦ ∫⁻ u, H t s u ∂unitMeasure)) := by
        apply Measurable.lintegral_prod_right
        have hAssoc : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) := by
          fun_prop
        exact hH.comp hAssoc
      exact lintegral_lintegral_swap hInner.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro s
      have hFix : Measurable (fun q : ℝ × ℝ ↦ (q.1, s, q.2)) := by fun_prop
      have hInner : Measurable (Function.uncurry (fun t u ↦ H t s u)) := hH.comp hFix
      exact lintegral_lintegral_swap hInner.aemeasurable

/-- Integrating the radial mass over both angles gives the original
mixed inverse mass of the coupled readouts. -/
theorem checkerboard_mixed_laplace_mass_in_ray_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {z z₀ z' : Ω → ℝ}
    (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z')
    (hPos : ∀ᵐ ω ∂μ, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω) :
    (∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ),
      ∫⁻ ω, ENNReal.ofReal (t ^ 2 * (1 - s)) * ENNReal.ofReal (z' ω *
        Real.exp (-(t * (s * z ω + (1 - s) * (u * z₀ ω + (1 - u) * z' ω))))) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂μ := by
  let F (v : (ℝ × ℝ × ℝ) × Ω) := ENNReal.ofReal (z' v.2 *
    Real.exp (-(v.1.1 * z v.2 + v.1.2.1 * z₀ v.2 + v.1.2.2 * z' v.2)))
  have hF : Measurable F := by dsimp only [F]; fun_prop
  calc
    _ = ∫⁻ pair, F pair ∂checkerboardLaplaceTripleMeasure.prod μ := by
      rw [checkerboard_lintegral_three_ray_coordinates_with μ hF]
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro ω
      dsimp only [F]
      rw [show -(t * (s * z ω + (1 - s) * (u * z₀ ω + (1 - u) * z' ω))) =
        -(t * s * z ω + t * (1 - s) * u * z₀ ω + t * (1 - s) * (1 - u) * z' ω) by ring]
    _ = _ := checkerboard_mixed_laplace_mass μ hmz hmz₀ hmz' hPos

end PEPSProofs.ReadoutBorn
