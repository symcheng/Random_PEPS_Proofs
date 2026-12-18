import PEPSProofs.CheckerboardCurveTransport

/-! Insert the ordinary readout in the inverse denominator using
the common reference tilt. The bound includes integrability of the
actual quotient, not only a bound on its real integral. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder NNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn


theorem cbCurve_exp_inverse {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ in Set.Ioi 0, Real.exp (-(t * x))) = x⁻¹ := by
  simp_rw [show ∀ t : ℝ, -(t * x) = -x * t by intro t; ring]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hx) 0]
  simp [one_div]

theorem cbCurve_reference_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {w y : Ω → ℝ} (hw : Integrable w μ) (hm : Measurable w) (hn : ∀ z, 0 ≤ w z)
    (hy : Measurable y) (hp : ∀ᵐ z ∂μ, 0 < y z)
    {f : ℝ → ℝ} {C : ℝ} (hf : CbCurveIntegral f C)
    (hl : ∀ t : ℝ, 0 ≤ t → (∫ z, Real.exp (-(t * y z)) * w z ∂μ) ≤ f t) :
    Integrable (fun z ↦ w z / y z) μ ∧ (∫ z, w z / y z ∂μ) ≤ C := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let F (p : ℝ × Ω) := Real.exp (-(p.1 * y p.2)) * w p.2
  have hF : Measurable F := by unfold F; fun_prop
  have h₀ (t : ℝ) (z : Ω) : 0 ≤ F (t,z) := mul_nonneg (Real.exp_pos _).le (hn z)
  have hi : Integrable F (ν.prod μ) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine hw.mono' (by unfold F; fun_prop) ?_
      filter_upwards [hp] with z hz
      rw [Real.norm_of_nonneg (h₀ t z)]
      exact mul_le_of_le_one_left (hn z) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (Set.mem_Ioi.mp ht).le hz.le)))
    · simp_rw [fun t z ↦ Real.norm_of_nonneg (h₀ t z)]
      apply hf.integrable.mono' hF.aestronglyMeasurable.integral_prod_right'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg (h₀ t))]
      exact hl t (Set.mem_Ioi.mp ht).le
  have he : (fun z ↦ ∫ t, F (t,z) ∂ν) =ᵐ[μ] fun z ↦ w z / y z := by
    filter_upwards [hp] with z hz
    dsimp only [F, ν]
    rw [integral_mul_const, cbCurve_exp_inverse hz, div_eq_mul_inv, mul_comm]
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_prod_symm F hi, integral_prod F hi]
  exact (integral_mono_ae hi.integral_prod_left hf.integrable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hl t (Set.mem_Ioi.mp ht).le)).trans hf.bound

variable {I : Type*} [Fintype I] [DecidableEq I] {U S D : Matrix I I ℂ}

def cbCurveQuotient (s : Fin 2) (U S D : Matrix I I ℂ) (g : CbCurveDraw I) :=
  cbCurveChosen s S D g / cbCurveReference U g

theorem cbCurve_two_denominators (s : Fin 2) (hrow : CheckerboardCurveTraceOne I 6)
    (hU : U.PosSemidef) (hu : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    Integrable (cbCurveQuotient s U S D) (cbCurveLaw I) ∧
    (∫ g, cbCurveQuotient s U S D g ∂cbCurveLaw I) ≤ cbCurveCost (‖S‖ ^ 2) hU * ‖D‖ ^ 2 := by
  have hw : Integrable (cbCurveChosen s S D) (cbCurveLaw I) :=
    (closedRowBlock_measurePreserving s).integrable_comp_of_integrable
      (cbCurve_rows_integrable (by decide : 4 < 6) hS hs D)
  have hm : Measurable (cbCurveChosen s S D) :=
    (measurable_cbCurveRows _ _).comp (closedRowBlock_measurePreserving s).measurable
  obtain ⟨hy, hp⟩ := cbCurve_reference_ae hU hu
  have hI : CbCurveIntegral (fun t ↦ cbCurveDensity (‖S‖ ^ 2) hU t * ‖D‖ ^ 2)
      (cbCurveCost (‖S‖ ^ 2) hU * ‖D‖ ^ 2) := by
    refine ⟨(cbCurve_density (sq_nonneg ‖S‖) hU hu).2.integrable.mul_const _, ?_⟩
    rw [integral_mul_const]
    exact le_rfl
  exact cbCurve_reference_bound hw hm (fun g ↦ cbCurve_rows_nonneg hS D (closedRowBlock s g))
    hy hp hI (fun _ ht ↦ cbCurve_tilt_estimate s hrow hU hu hS hs hD hd ht)

end PEPSProofs.ReadoutBorn
