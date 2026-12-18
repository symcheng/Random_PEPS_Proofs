import PEPSProofs.CheckerboardCurveTilt
import PEPSProofs.CheckerboardWardProbes

/-! Specialize the scalar integral to the two physical blocks of the
ordinary input. At angle zero each eigenvalue is repeated twelve times. -/

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}

def cbCurveSpectrum (hU : U.PosSemidef) (i : Fin 6 × (I × Fin 2)) :=
  cbWardSpectrum 0 U U hU hU (θ := 0) ⟨le_rfl, zero_le_one⟩ i.2

theorem cbCurve_spectrum (hU : U.PosSemidef) (hu : U.trace = 1) :
    (∀ i, 0 ≤ cbCurveSpectrum hU i) ∧ (∑ i, cbCurveSpectrum hU i) = 1 ∧
    (∑ i, cbCurveSpectrum hU i ^ 2) = ‖U‖ ^ 2 / 12 := by
  have h : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, cbWard_spectral_trace 0 U U hU hU hu hu h,
    (cbWard_spectral_purity 0 U U hU hU h).trans ?_⟩
  · intro i
    have hB := checkerboardRootRayBlocks_posSemidef (0 : Fin 2) U U U hU hU hU h.1
      (sub_nonneg.mpr h.2) (le_refl (0 : ℝ))
    exact mul_nonneg (by norm_num) ((hB i.2.2).eigenvalues_nonneg _)
  · simp [cbWardBlockPurity, checkerboardRootRayBlocks, norm_smul]
    ring

def cbCurveDensity (P : ℝ) (hU : U.PosSemidef) (t : ℝ) :=
  let v := 1 + t / 12 * Real.sqrt (P * ‖U‖ ^ 2)
  let u := min 1 (v ^ 2 * P)
  v * cbCurveR u * (1 + t / 12 * u / 2) * checkerboardGaussianRayNormalizer (cbCurveSpectrum hU) t

def cbCurveCost (P : ℝ) (hU : U.PosSemidef) :=
  ∫ t : ℝ in Set.Ioi 0, cbCurveDensity P hU t

theorem cbCurve_density {P : ℝ} (hp : 0 ≤ P) (hU : U.PosSemidef) (hu : U.trace = 1) :
    0 ≤ cbCurveCost P hU ∧ CbCurveIntegral (cbCurveDensity P hU) (cbCurveSeries P (‖U‖ ^ 2)) := by
  obtain ⟨he, hs, hc⟩ := cbCurve_spectrum hU hu
  let v (t : ℝ) := 1 + t / 12 * Real.sqrt (P * ‖U‖ ^ 2)
  let u (t : ℝ) := min 1 (v t ^ 2 * P)
  have hσ (t : ℝ) : u t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg (sq_nonneg _) hp), min_le_left _ _⟩
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ cbCurveDensity P hU t := by
    have hr := (cbCurve_quadratic (hσ t)).1
    have hv : 0 ≤ v t := by unfold v; positivity
    have ht' := (hσ t).1
    exact mul_nonneg (mul_nonneg (mul_nonneg hv hr) (by positivity))
      (cbCurve_normalizer_nonneg he ht.le)
  refine ⟨setIntegral_nonneg measurableSet_Ioi hn, ?_⟩
  refine cbCurve_integral_of_spectral he hs hc (FrontierHaar.frobenius_sq_le_one_of_density U hU hu)
    hp (f := cbCurveDensity P hU) ?_ ?_
  · unfold cbCurveDensity cbCurveR checkerboardGaussianRayNormalizer
    fun_prop
  exact fun t ht ↦ ⟨hn t ht, u t, v t, hσ t, le_rfl, min_le_right _ _, le_rfl⟩

theorem cbCurve_cost {P : ℝ} (hp : 0 ≤ P) (hU : U.PosSemidef) (hu : U.trace = 1) :
    0 ≤ cbCurveCost P hU ∧ cbCurveCost P hU ≤ cbCurveSeries P (‖U‖ ^ 2) := by
  obtain ⟨hn, hb⟩ := cbCurve_density hp hU hu
  exact ⟨hn, hb.bound⟩

end PEPSProofs.ReadoutBorn
