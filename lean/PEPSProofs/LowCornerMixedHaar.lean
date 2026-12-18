import PEPSProofs.LowCornerMixedOperator

/-! Haar averaging of the centered insertion and of the radial correction. -/

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundaryDirection BoundarySample boundaryHaar
  boundaryRotatedObservable boundaryFactor)

variable {I : Type*} [Fintype I] [DecidableEq I] {D k : ℕ} (es : List (Endpoint D))

abbrev Joint (es : List (Endpoint D)) (I : Type*) :=
  Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ

private theorem observable_continuous (a : BoundaryDirection es) :
    Continuous (fun U ↦ boundaryRotatedObservable es U a) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih =>
    change Continuous (fun U : unitaryGroup (Fin e.Dim) ℂ × BoundarySample es ↦
      e.rotated a.1 U.1 ⊗ₖ boundaryRotatedObservable es U.2 a.2)
    have h₁ : Continuous (e.rotated a.1) := by
      unfold Endpoint.rotated
      exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
    have h₂ := ih a.2
    refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.kroneckerMap_apply]
    exact ((continuous_apply j.1).comp ((continuous_apply i.1).comp
      (h₁.comp continuous_fst))).mul ((continuous_apply j.2).comp ((continuous_apply i.2).comp
        (h₂.comp continuous_snd)))

omit [Fintype I] [DecidableEq I] in
theorem coefficient_continuous (A : Joint es I) (a : BoundaryDirection es) :
    Continuous (fun U ↦ checkerboardSpectatorCoefficient es A U a) := by
  have h := observable_continuous es a
  refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
  change Continuous (fun U ↦ readRight A (boundaryRotatedObservable es U a) i j)
  simp only [readRight_apply]
  exact continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _ fun u _ ↦
    continuous_const.mul ((continuous_apply r).comp ((continuous_apply u).comp h))

def spectatorEnergy (A : Joint es I) (U : BoundarySample es) :=
  ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es A U a)

omit [DecidableEq I] in
theorem spectatorEnergy_nonneg (A : Joint es I) (U : BoundarySample es) :
    0 ≤ spectatorEnergy es A U := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq I] in
private theorem sqrt_energy_memLp (A : Joint es I) :
    MemLp (fun U ↦ Real.sqrt (spectatorEnergy es A U)) 2 (boundaryHaar es) := by
  have hi : Integrable (spectatorEnergy es A) (boundaryHaar es) :=
    checkerboardSpectator_energy_integrable es A
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, Real.sq_sqrt (spectatorEnergy_nonneg es A _)] using hi

omit [DecidableEq I] in
theorem integral_pair_le (A B : Joint es I) {f : BoundarySample es → ℝ}
    (hf : ∀ U, |f U| ≤ Real.sqrt (spectatorEnergy es A U) * Real.sqrt (spectatorEnergy es B U)) :
    |∫ U, f U ∂boundaryHaar es| ≤
      Real.sqrt (∫ U, spectatorEnergy es A U ∂boundaryHaar es) *
        Real.sqrt (∫ U, spectatorEnergy es B U ∂boundaryHaar es) := by
  have hA := sqrt_energy_memLp es A
  have hB := sqrt_energy_memLp es B
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hA.integrable_mul hB)
    (ae_of_all _ fun U ↦ (Real.norm_eq_abs _).trans_le (hf U))).trans ?_
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := boundaryHaar es)
    (f := fun U ↦ Real.sqrt (spectatorEnergy es A U))
    (g := fun U ↦ Real.sqrt (spectatorEnergy es B U)) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hA) (by simpa only [ENNReal.ofReal_ofNat] using hB)
  simpa only [Pi.mul_apply, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (spectatorEnergy_nonneg es A _), Real.sq_sqrt (spectatorEnergy_nonneg es B _)] using h

namespace MixedSpectrum

variable (s : MixedSpectrum I k)

def pairing (t : ℝ) (A B : Joint es I) (U : BoundarySample es) :=
  ∑ a, (s.W t (checkerboardSpectatorCoefficient es A U a) *
    checkerboardSpectatorCoefficient es B U a).trace.re

theorem pairing_bound (A B : Joint es I) (U : BoundarySample es) {t : ℝ} (ht : 0 ≤ t) :
    |s.pairing es t A B U| ≤ Real.sqrt (spectatorEnergy es A U) * Real.sqrt (spectatorEnergy es B U) := by
  let X := checkerboardSpectatorCoefficient es A U
  let Y := checkerboardSpectatorCoefficient es B U
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (Real.sum_sqrt_mul_sqrt_le Finset.univ (f := fun a ↦ frobeniusNormSq (X a))
      (g := fun a ↦ frobeniusNormSq (Y a)) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)))
  refine Finset.sum_le_sum fun a _ ↦ (Complex.abs_re_le_norm _).trans ?_
  rw [← Real.sqrt_mul (show 0 ≤ frobeniusNormSq (X a) from sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  have h := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq (s.W t (X a))ᴴ (Y a)
  have hAdj : frobeniusNormSq (s.W t (X a))ᴴ = frobeniusNormSq (s.W t (X a)) := by
    unfold frobeniusNormSq
    rw [frobenius_norm_conjTranspose]
  rw [conjTranspose_conjTranspose, hAdj] at h
  exact h.trans (mul_le_mul_of_nonneg_right (s.W_bound _ ht) (sq_nonneg _))

theorem pairing_integrable (t : ℝ) (A B : Joint es I) :
    Integrable (s.pairing es t A B) (boundaryHaar es) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  refine continuous_finsetSum _ fun a _ ↦ ?_
  have hX : Continuous (fun U ↦ s.W t (checkerboardSpectatorCoefficient es A U a)) := by
    unfold W checkerboardWhitenedInput
    exact (continuous_const.mul (coefficient_continuous es A a)).mul continuous_const
  exact Complex.continuous_re.comp (hX.matrix_mul (coefficient_continuous es B a)).matrix_trace

/-- Retain the actual Haar energy of the error, and use the four-thirds
estimate only on the centered insertion. -/
theorem K_pairing_bound [NeZero k] (E : Matrix I I ℂ) (A B : Joint es I)
    (hE : E.IsHermitian) (hB : B.PosSemidef)
    (hmarg : partialTraceRight B = diagonal (fun i ↦ (s.v i : ℂ))) {t : ℝ} (ht : 0 ≤ t) :
    |mixedRow k * ∫ U, s.pairing es t A (s.K t E B) U ∂boundaryHaar es| ≤
      cbSigned_price es k E A * (7 / 6) := by
  have hK : (∫ U, spectatorEnergy es (s.K t E B) U ∂boundaryHaar es) ≤
      boundaryFactor es * (4 / 3 * frobeniusNormSq E) :=
    (checkerboardSpectator_energy_integral_le es _).trans
      (mul_le_mul_of_nonneg_left (s.K_bound E B hE hB hmarg ht) (FrontierHaar.boundaryFactor_nonneg es))
  have hroot : Real.sqrt (∫ U, spectatorEnergy es (s.K t E B) U ∂boundaryHaar es) ≤
      Real.sqrt (boundaryFactor es) * (7 / 6 * Real.sqrt (frobeniusNormSq E)) := by
    refine (Real.sqrt_le_sqrt hK).trans ?_
    rw [Real.sqrt_mul (FrontierHaar.boundaryFactor_nonneg es), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg mixedRow_nonneg]
  refine (mul_le_mul_of_nonneg_left ((integral_pair_le es A (s.K t E B)
    (fun U ↦ s.pairing_bound es _ _ U ht)).trans
    (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))) mixedRow_nonneg).trans_eq ?_
  unfold cbSigned_price mixedRow spectatorEnergy
  ring

end MixedSpectrum

end PEPSProofs.LowCorner
