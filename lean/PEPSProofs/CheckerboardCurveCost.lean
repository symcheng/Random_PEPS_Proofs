import PEPSProofs.CheckerboardCurveReference
import PEPSProofs.CheckerboardReferenceLift

/-! The reference price is measurable even at repeated eigenvalues.
Write the normalizer as a Gaussian expectation before integrating in t. -/

open Matrix MeasureTheory QICLean.ComplexGaussian Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

theorem measurable_cbCurveReference {U : Ω → Matrix I I ℂ} (hU : Measurable U) :
    Measurable (fun y : Ω × CbCurveDraw I ↦ cbCurveReference (U y.1) y.2) := by
  unfold cbCurveReference cbWardRay
  refine Finset.measurable_fun_sum _ fun u _ ↦ ?_
  simp only [checkerboardRootRayBlocks, sub_zero, zero_smul, add_zero, ite_self,
    gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    Complex.re_sum]
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  have hg : Measurable (fun g : Sample (Fin 6 × I) ↦ gaussianProbeMatrix g j i) := by
    simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_apply]
    fun_prop
  have hm : Measurable (fun z ↦ (1 * (↑(2 : ℕ))⁻¹ : ℝ) • U z i j) :=
    by have h := hU.eval_matrix (i := i) (j := j)
       fun_prop
  exact Complex.continuous_re.measurable.comp ((hm.comp measurable_fst).mul
    ((hg.comp (closedRowBlock_measurePreserving u).measurable).comp measurable_snd))

theorem measurable_cbCurveMass {U : Ω → Matrix I I ℂ} (hU : Measurable U) :
    Measurable (fun y : Ω × ℝ ↦
      checkerboardRayMass (cbCurveLaw I) (cbCurveReference (U y.1)) y.2) := by
  have he := (measurable_cbCurveReference hU).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable (fun p : (Ω × ℝ) × CbCurveDraw I ↦ (p.1.1, p.2)))
  have hm : Measurable (fun p : (Ω × ℝ) × CbCurveDraw I ↦
      Real.exp (-(p.1.2 * cbCurveReference (U p.1.1) p.2))) :=
    ((measurable_snd.comp measurable_fst).mul he).neg.exp
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_cbCurveCost [DecidableEq I] {U : Ω → Matrix I I ℂ} (hU : Measurable U)
    (hp : ∀ z, (U z).PosSemidef) {P : Ω → ℝ} (hP : Measurable P) :
    Measurable (fun z ↦ cbCurveCost (P z) (hp z)) := by
  let F (q : Ω × ℝ) :=
    let v := 1 + q.2 / 12 * Real.sqrt (P q.1 * ‖U q.1‖ ^ 2)
    let u := min 1 (v ^ 2 * P q.1)
    v * cbCurveR u * (1 + q.2 / 12 * u / 2) *
      checkerboardRayMass (cbCurveLaw I) (cbCurveReference (U q.1)) q.2
  have hF : Measurable F := by
    have hn := measurable_cbWardNorm hU
    unfold F cbCurveR
    exact Measurable.mul (by fun_prop) (measurable_cbCurveMass hU)
  have hEq : (fun z ↦ cbCurveCost (P z) (hp z)) =
      (fun z ↦ ∫ t in Set.Ioi (0 : ℝ), F (z,t)) := by
    funext z
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    obtain ⟨hr, hw, he⟩ := cbCurve_reference_rotation (hp z)
    exact congrArg (_ * ·) (gaussianRay_mass_of_transport hr hw he (Set.mem_Ioi.mp ht).le).symm
  rw [hEq]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

end PEPSProofs.ReadoutBorn
