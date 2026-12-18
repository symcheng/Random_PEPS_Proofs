import PEPSProofs.AmplitudeFinitePowersVariance
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import QICLean.Algebra.PosSemidefSupport

/-! Mean logarithm of a single exponential and of a pure-state insertion. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ProbabilityTheory QICLean.ComplexGaussian ReadoutBorn
open scoped Matrix ComplexOrder

theorem column_log :
    Integrable (fun x ↦ Real.log (gaussianColumnMean x)) (law (Fin 1)) ∧
      (∫ x, Real.log (gaussianColumnMean x) ∂law (Fin 1)) = -Real.eulerMascheroniConstant := by
  have hm := gaussianColumnEnergy_measurePreserving_gamma (p := 1) zero_lt_one
  have h : (∫ x, Real.log (gaussianColumnMean x) ∂law (Fin 1)) = -Real.eulerMascheroniConstant := by
    simp only [gaussianColumnMean, Nat.cast_one, div_one]
    have hpdf : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
    rw [← integral_map hm.aemeasurable Real.measurable_log.aestronglyMeasurable, hm.map_eq,
      Nat.cast_one, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hpdf
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) Real.log,
      Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg,
      ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one zero_lt_one x),
      smul_eq_mul]
    by_cases hx : 0 ≤ x <;> simp [gammaPDFReal, Set.indicator, hx, mul_comm]
  refine ⟨Integrable.of_integral_ne_zero ?_, h⟩
  rw [h]
  exact ne_of_lt (by linarith [Real.one_half_lt_eulerMascheroniConstant])

variable {I : Type*} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem pure_spectrum (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (he : ρ * ρ = ρ) :
    ∃ i, hρ.isHermitian.eigenvalues i = 1 ∧
      ∀ j, j ≠ i → hρ.isHermitian.eigenvalues j = 0 := by
  let w := hρ.isHermitian.eigenvalues
  have hsum : ∑ i, w i = 1 := by
    simpa [ht, Complex.re_sum, w] using (congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues).symm
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have h1 := (hρ.isHermitian.eigenvalues_idem_eq_zero_or_one he i).resolve_left hn
  refine ⟨i, h1, fun j hj ↦ ?_⟩
  have hz : ∑ k ∈ Finset.univ.erase i, w k = 0 := by
    rw [Finset.sum_erase_eq_sub hi, hsum, show w i = 1 from h1, sub_self]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hρ.eigenvalues_nonneg k)).mp hz j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

theorem pure_log (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (he : ρ * ρ = ρ) :
    (∫ x, Real.log (gaussianProbeTrace ρ x) ∂law (Fin 1 × I)) = -Real.eulerMascheroniConstant := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let w := hρ.isHermitian.eigenvalues
  have hd : (U : Matrix I I ℂ)ᴴ * ρ * (U : Matrix I I ℂ) = Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    have h := hρ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
  obtain ⟨i, hi, hz⟩ := pure_spectrum hρ ht he
  let Y (x : Sample (Fin 1 × I)) := gaussianArrayColumns (gaussianRotateRows 1 U x) i
  have hY : MeasurePreserving Y (law (Fin 1 × I)) (law (Fin 1)) :=
    (measurePreserving_eval _ i).comp
      ((gaussianArrayColumns_measurePreserving 1).comp (gaussianRotateRows_measurePreserving 1 U))
  have hread (x : Sample (Fin 1 × I)) : gaussianProbeTrace ρ x = gaussianColumnMean (Y x) := by
    rw [← gaussianProbeTrace_conjugate U ρ x, hd, gaussianProbeTrace_diagonal, gaussianDiagonalProbe,
      Finset.sum_eq_single i]
    · rw [show w i = 1 from hi, one_mul]
    · exact fun j _ hj ↦ by rw [show w j = 0 from hz j hj, zero_mul]
    · simp
  simp_rw [hread]
  exact (integral_map hY.aemeasurable
    (hY.map_eq.symm ▸ column_log.1 : Integrable (fun x ↦ Real.log (gaussianColumnMean x))
      (Measure.map Y (law (Fin 1 × I)))).aestronglyMeasurable).symm.trans (by
        rw [hY.map_eq]; exact column_log.2)

end PEPSProofs.AmplitudeFinitePowers
