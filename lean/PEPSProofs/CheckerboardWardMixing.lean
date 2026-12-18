import PEPSProofs.CheckerboardWardPrices
import Mathlib.MeasureTheory.Integral.Prod

/-! The two denominators in fd:eq:checker6delete share one Gaussian
draw. Mixing them over the unit interval preserves each charge exactly. -/

open MeasureTheory
noncomputable section

namespace PEPSProofs.ReadoutBorn

def cbWardKernel (a b θ : ℝ) := a * b / (θ * a + (1 - θ) * b) ^ 2

theorem cbWard_line_pos {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ∈ Set.uIcc (0 : ℝ) 1) : 0 < θ * a + (1 - θ) * b := by
  rw [Set.uIcc_of_le zero_le_one] at hθ
  by_cases h : θ = 0
  · simpa only [h, zero_mul, sub_zero, one_mul, zero_add] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm h)) ha)
    (mul_nonneg (sub_nonneg.mpr hθ.2) hb.le)

theorem cbWard_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (cbWardKernel a b) volume 0 1 ∧
      (∫ θ in (0 : ℝ)..1, cbWardKernel a b θ) = 1 := by
  have hc : ContinuousOn (cbWardKernel a b) (Set.uIcc (0 : ℝ) 1) := by
    unfold cbWardKernel
    exact continuousOn_const.div (by fun_prop)
      (fun θ hθ ↦ pow_ne_zero 2 (cbWard_line_pos ha hb hθ).ne')
  have hi : IntervalIntegrable (cbWardKernel a b) volume 0 1 := hc.intervalIntegrable
  let F (θ : ℝ) := θ * a / (θ * a + (1 - θ) * b)
  have hd (θ) (hθ : θ ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt F (cbWardKernel a b θ) θ := by
    have h₁ : HasDerivAt (fun x : ℝ ↦ x * a) (1 * a) θ :=
      (hasDerivAt_id' θ).mul_const a
    have h₂ := ((hasDerivAt_id' θ).const_sub 1).mul_const b
    convert h₁.div (h₁.add h₂) (cbWard_line_pos ha hb hθ).ne' using 1
    simp only [Pi.add_apply, cbWardKernel]
    ring
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F, ha.ne']

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} [SFinite μ]

/-- Fubini follows from the original charge being integrable. The
kernel has mass one even when the two denominators coincide. -/
theorem cbWard_unit_kernel {w : Ω → ℝ} (hw : Integrable w μ) (K : Ω → ℝ → ℝ)
    (hm : Measurable (Function.uncurry K))
    (hk : ∀ᵐ z ∂μ, (∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ K z s) ∧
      IntervalIntegrable (K z) volume 0 1 ∧ (∫ s in (0 : ℝ)..1, K z s) = 1) :
    let L := fun s ↦ ∫ z, K z s * w z ∂μ
    IntervalIntegrable L volume 0 1 ∧ (∫ s in (0 : ℝ)..1, L s) = ∫ z, w z ∂μ := by
  intro L
  let ν := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f (u : Ω × ℝ) := K u.1 u.2 * w u.1
  have hf : AEMeasurable f (μ.prod ν) :=
    hm.aemeasurable.mul (hw.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have he : ∀ᵐ z ∂μ, (∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ K z s) ∧
      Integrable (K z) ν ∧ (∫ s, K z s ∂ν) = 1 := by
    filter_upwards [hk] with z hz
    rw [intervalIntegral.integral_of_le zero_le_one] at hz
    exact ⟨hz.1, (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hz.2.1, hz.2.2⟩
  have hi : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [he] with z hz
      exact hz.2.1.mul_const (w z)
    · refine hw.norm.congr ?_
      filter_upwards [he] with z hz
      suffices (∫ s, ‖f (z, s)‖ ∂ν) = ∫ s, K z s * ‖w z‖ ∂ν by
        rw [integral_mul_const, hz.2.2, one_mul] at this
        exact this.symm
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (norm_mul _ _).trans (congrArg (· * ‖w z‖) (Real.norm_of_nonneg (hz.1 s hs)))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi.integral_prod_right, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ s, ∫ z, f (z, s) ∂μ ∂ν) = _
  rw [← integral_prod_symm f hi, integral_prod f hi]
  refine integral_congr_ae ?_
  filter_upwards [he] with z hz
  simp only [f, integral_mul_const, hz.2.2, one_mul]

theorem cbWard_mixing {w a b : Ω → ℝ} (hw : Integrable w μ)
    (_hm : Measurable w) (ha : Measurable a) (hb : Measurable b)
    (hpos : ∀ᵐ z ∂μ, 0 < a z ∧ 0 < b z) :
    let L := fun θ ↦ ∫ z, cbWardKernel (a z) (b z) θ * w z ∂μ
    IntervalIntegrable L volume 0 1 ∧ (∫ θ in (0 : ℝ)..1, L θ) = ∫ z, w z ∂μ := by
  refine cbWard_unit_kernel hw (fun z ↦ cbWardKernel (a z) (b z)) ?_ ?_
  · unfold Function.uncurry cbWardKernel
    fun_prop
  filter_upwards [hpos] with z hz
  exact ⟨fun _ _ ↦ div_nonneg (mul_nonneg hz.1.le hz.2.le) (sq_nonneg _),
    cbWard_kernel hz.1 hz.2⟩

theorem cbWard_mixing_sum {w a b : J → Ω → ℝ} (hw : ∀ j, Integrable (w j) μ)
    (hm : ∀ j, Measurable (w j)) (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (hpos : ∀ j, ∀ᵐ z ∂μ, 0 < a j z ∧ 0 < b j z) :
    let L := fun θ ↦ cbWardMass μ (fun j z ↦ cbWardKernel (a j z) (b j z) θ * w j z)
    IntervalIntegrable L volume 0 1 ∧ (∫ θ in (0 : ℝ)..1, L θ) = cbWardMass μ w := by
  intro L
  let F (j : J) (θ : ℝ) := ∫ z, cbWardKernel (a j z) (b j z) θ * w j z ∂μ
  have h (j : J) := cbWard_mixing (hw j) (hm j) (ha j) (hb j) (hpos j)
  have hi (j : J) (_ : j ∈ Finset.univ) : IntervalIntegrable (F j) volume 0 1 := (h j).1
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrable_finsetSum _ fun j hj ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hi j hj))
  · exact (intervalIntegral.integral_finsetSum hi).trans (Finset.sum_congr rfl fun j _ ↦ (h j).2)

/-- Keep the same coefficient and input weight for every angle.
The only integral inequalities used are the two input purity moments
and the fixed-angle estimate before averaging the combined denominator. -/
theorem cbWard_protected (keep : Bool) {q a b w t u : J → Ω → ℝ} {p : ℝ → J → Ω → ℝ}
    {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ j, Integrable (q j) μ) (hm : ∀ j, Measurable (q j))
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (hpos : ∀ j, ∀ᵐ z ∂μ, 0 < a j z ∧ 0 < b j z)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z)
    (ht : ∀ j, Measurable (t j)) (hu : ∀ j, Measurable (u j))
    (ht₁ : ∀ j, ∀ᵐ z ∂μ, t j z ∈ Set.Icc (0 : ℝ) 1)
    (hu₁ : ∀ j, ∀ᵐ z ∂μ, u j z ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ θ j, Measurable (p θ j))
    (hpu : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ j z, 0 ≤ p θ j z ∧
      p θ j z ≤ cbWardLeft θ * t j z + cbWardRight θ * u j z)
    {first second : ℝ} (hrates : CbWardRates first second)
    (hT : cbWardMomentBounds first second μ w t) (hU : cbWardMomentBounds first second μ w u)
    (hfixed : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      cbWardMass μ (fun j z ↦ cbWardKernel (a j z) (b j z) θ * q j z) ≤
        cbWardRow keep * (R * cbWardMass μ
          (fun j z ↦ cbWardFactor (cbWardCorrection keep) (p θ j z) * w j z))) :
    cbWardMass μ q ≤ cbWardPrice keep * (R * cbWardMass μ w) := by
  obtain ⟨hi, he⟩ := cbWard_mixing_sum hq hm ha hb hpos
  rw [← he]
  apply cbWard_integrate keep hi
  intro θ hθ
  have hc : 0 ≤ cbWardRow keep := by cases keep <;> norm_num [cbWardRow]
  have h := cbWard_mass_bound μ keep hθ hw h₀ ht hu (hp θ) ht₁ hu₁ (hpu θ hθ) hrates hT hU
  refine (hfixed θ hθ).trans ?_
  rw [mul_left_comm (cbWardAverage keep θ) R]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hR) hc

end PEPSProofs.ReadoutBorn
