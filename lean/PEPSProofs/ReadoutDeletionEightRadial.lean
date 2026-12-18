import QICLean.Probability.HaarProjection

/-! A radial test and a scale-invariant test factor under the complex Gaussian law. -/

open MeasureTheory ProbabilityTheory Matrix QICLean.HaarProjection
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem continuous_readoutStarAction {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun p : unitaryGroup ι ℂ × EuclideanSpace ℂ ι ↦ starAction p.1 p.2) := by
  change Continuous (fun p : unitaryGroup ι ℂ × EuclideanSpace ℂ ι ↦
    WithLp.toLp 2 (star (p.1 : Matrix ι ι ℂ) *ᵥ p.2.ofLp))
  fun_prop

private theorem readoutStarAction_smul_rotate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : unitaryGroup ι ℂ) (r : ℝ) (x y : EuclideanSpace ℂ ι)
    (h : y.ofLp = (r : ℂ) • ((V : Matrix ι ι ℂ) *ᵥ x.ofLp)) :
    starAction U y = r • starAction (V⁻¹ * U) x := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_starAction, WithLp.ofLp_smul, ofLp_starAction, h, mulVec_smul, mulVec_mulVec]
  simp [star_mul]

private theorem angularHaar_lintegral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℂ ι → ℝ≥0∞) (ha : Measurable a)
    (hScale : ∀ r : ℝ, 0 < r → ∀ y, a (r • y) = a y)
    {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    (∫⁻ U, a (starAction U y) ∂unitaryHaar ι) =
    ∫⁻ U, a (starAction U x) ∂unitaryHaar ι := by
  let r : ℝ := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  have hn : ‖r⁻¹ • y‖ = 1 := by simp [r, norm_smul, hy]
  obtain ⟨V, hV⟩ := exists_unitary_mulVec_eq hx hn
  have hRy : y.ofLp = (r : ℂ) • ((V : Matrix ι ι ℂ) *ᵥ x.ofLp) := by
    rw [hV, WithLp.ofLp_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  calc
    _ = ∫⁻ U, a (starAction (V⁻¹ * U) x) ∂unitaryHaar ι := by
      apply lintegral_congr
      intro U
      rw [readoutStarAction_smul_rotate V U r x y hRy, hScale r hr]
    _ = _ := by
      have hm : Measurable (fun U : unitaryGroup ι ℂ ↦ a (starAction U x)) :=
        ha.comp ((continuous_readoutStarAction (ι := ι)).comp
          (continuous_id.prodMk continuous_const : Continuous (fun U : unitaryGroup ι ℂ ↦ (U, x)))).measurable
      have hP : MeasurePreserving (fun U ↦ V⁻¹ * U) (unitaryHaar ι) (unitaryHaar ι) :=
        measurePreserving_mul_left (unitaryHaar ι) V⁻¹
      exact hP.lintegral_comp hm

/-- A Haar rotation of any fixed unit vector and a Gaussian give the
same expectation on every measurable scale-invariant test. -/
theorem readoutHaar_angular_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1)
    (a : EuclideanSpace ℂ ι → ℝ≥0∞) (ha : Measurable a)
    (hScale : ∀ r : ℝ, 0 < r → ∀ y, a (r • y) = a y) :
    (∫⁻ U, a (starAction U x) ∂unitaryHaar ι) =
      ∫⁻ y, a y ∂stdGaussian (EuclideanSpace ℂ ι) := by
  let μ := stdGaussian (EuclideanSpace ℂ ι)
  let ν := unitaryHaar ι
  let A := ∫⁻ U, a (starAction U x) ∂ν
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hnull : μ {0} = 0 := stdGaussian_singleton_zero hx0
  have hHaar : (fun y ↦ ∫⁻ U, a (starAction U y) ∂ν) =ᵐ[μ] fun _ ↦ A := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    exact angularHaar_lintegral_eq a ha hScale hx hy
  change A = ∫⁻ y, a y ∂μ
  have hM' : Measurable (fun p : unitaryGroup ι ℂ × EuclideanSpace ℂ ι ↦
      a (starAction p.1 p.2)) := ha.comp continuous_readoutStarAction.measurable
  calc
    _ = ∫⁻ y, ∫⁻ U, a (starAction U y) ∂ν ∂μ := by
      rw [lintegral_congr_ae hHaar, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ U, ∫⁻ y, a (starAction U y) ∂μ ∂ν :=
      (lintegral_lintegral_swap (μ := ν) (ν := μ) (f := fun U y ↦ a (starAction U y)) hM'.aemeasurable).symm
    _ = _ := by
      have key (U : unitaryGroup ι ℂ) :
          ∫⁻ y, a (starAction U y) ∂μ = ∫⁻ y, a y ∂μ :=
        (MeasurePreserving.mk (starAction U).continuous.measurable
          (stdGaussian_map (starAction U))).lintegral_comp ha
      simp only [key, lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 600000 in
/-- A radial weight and an angular function factor under the complex
standard Gaussian law. The angular function can be any measurable
nonnegative function invariant under positive scalar multiplication. -/
theorem stdGaussian_radial_angular_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1)
    (f : ℝ → ℝ≥0∞) (a : EuclideanSpace ℂ ι → ℝ≥0∞)
    (hf : Measurable f) (ha : Measurable a)
    (hScale : ∀ r : ℝ, 0 < r → ∀ y, a (r • y) = a y) :
    (∫⁻ y, f ‖y‖ * a y ∂stdGaussian (EuclideanSpace ℂ ι)) =
      (∫⁻ y, f ‖y‖ ∂stdGaussian (EuclideanSpace ℂ ι)) *
        ∫⁻ y, a y ∂stdGaussian (EuclideanSpace ℂ ι) := by
  let μ := stdGaussian (EuclideanSpace ℂ ι)
  let ν := unitaryHaar ι
  let A := ∫⁻ U, a (starAction U x) ∂ν
  let F := fun y : EuclideanSpace ℂ ι ↦ f ‖y‖
  have hF : Measurable F := hf.comp continuous_norm.measurable
  have hM : Measurable (fun p : unitaryGroup ι ℂ × EuclideanSpace ℂ ι ↦
      F p.2 * a (starAction p.1 p.2)) :=
    (hF.comp measurable_snd).mul (ha.comp continuous_readoutStarAction.measurable)
  have hGaussian (U : unitaryGroup ι ℂ) :
      ∫⁻ y, F y * a (starAction U y) ∂μ = ∫⁻ y, F y * a y ∂μ := by
    have hP : MeasurePreserving (starAction U) μ μ :=
      ⟨(starAction U).continuous.measurable, stdGaussian_map _⟩
    have hG :=
      hP.lintegral_comp (f := fun y : EuclideanSpace ℂ ι ↦ F y * a y) (hF.mul ha)
    simpa only [F, (starAction U).norm_map] using hG
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hnull : μ {0} = 0 := stdGaussian_singleton_zero hx0
  have hHaar : (fun y ↦ ∫⁻ U, a (starAction U y) ∂ν) =ᵐ[μ] fun _ ↦ A := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    exact angularHaar_lintegral_eq a ha hScale hx hy
  have factor :
      (∫⁻ y, F y * a y ∂μ) = (∫⁻ y, F y ∂μ) * A := by
    calc
      _ = ∫⁻ U, ∫⁻ y, F y * a (starAction U y) ∂μ ∂ν := by simp only [hGaussian, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ y, ∫⁻ U, F y * a (starAction U y) ∂ν ∂μ :=
        lintegral_lintegral_swap (μ := ν) (ν := μ) hM.aemeasurable
      _ = ∫⁻ y, F y * A ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hHaar] with y hy
        have hm : Measurable (fun U : unitaryGroup ι ℂ ↦ a (starAction U y)) :=
          ha.comp ((continuous_readoutStarAction (ι := ι)).comp
          (continuous_id.prodMk continuous_const : Continuous (fun U : unitaryGroup ι ℂ ↦ (U, y)))).measurable
        rw [lintegral_const_mul _ hm, hy]
      _ = _ := lintegral_mul_const _ hF
  rw [show A = ∫⁻ y, a y ∂μ from readoutHaar_angular_lintegral hx a ha hScale] at factor
  exact factor

end PEPSProofs.ReadoutBorn
