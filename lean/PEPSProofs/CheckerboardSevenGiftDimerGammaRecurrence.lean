import PEPSProofs.CheckerboardSevenGiftDimerRecipient
import Mathlib.RingTheory.PowerSeries.Derivative
import QICLean.Algebra.HermitianTracePower

/-! The exact power-sum recurrence for the weighted Gaussian recipient
moments. This organizes the conditional moments by cycle length. -/

open Matrix
open scoped BigOperators PowerSeries
noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private def dimerGeometric (w : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ w ^ n

private def dimerLinear (w : ℝ) : ℝ⟦X⟧ := 1 - PowerSeries.C w * PowerSeries.X

private theorem dimerLinear_mul_geometric (w : ℝ) : dimerLinear w * dimerGeometric w = 1 := by
  have hShift (n : ℕ) :
      PowerSeries.coeff n ((PowerSeries.C w * PowerSeries.X) * dimerGeometric w) =
        if 1 ≤ n then w * w ^ (n - 1) else 0 := by
    rw [show (PowerSeries.C w * PowerSeries.X) * dimerGeometric w =
      (PowerSeries.C w * dimerGeometric w) * PowerSeries.X ^ 1 by rw [pow_one]; ring,
      PowerSeries.coeff_mul_X_pow']
    split_ifs
    · rw [PowerSeries.coeff_C_mul, dimerGeometric, PowerSeries.coeff_mk]
    · rfl
  ext n
  rw [dimerLinear, sub_mul, one_mul, map_sub, hShift, dimerGeometric, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [pow_succ']

private theorem dimerGeometric_derivative (w : ℝ) :
    PowerSeries.derivative (dimerGeometric w) = PowerSeries.C w * dimerGeometric w ^ 2 := by
  let u : (ℝ⟦X⟧)ˣ :=
    ⟨dimerLinear w, dimerGeometric w, dimerLinear_mul_geometric w,
      (mul_comm _ _).trans (dimerLinear_mul_geometric w)⟩
  have h := PowerSeries.derivative_inv u
  change PowerSeries.derivative (dimerGeometric w) =
    -(dimerGeometric w ^ 2) * PowerSeries.derivative (dimerLinear w) at h
  rw [h]
  simp only [dimerLinear, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, mul_zero, add_zero,
    zero_sub, neg_mul_neg, mul_one]
  ac_rfl

private def dimerGammaFactor (a : ℕ) (w : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.rescale (-w) (PowerSeries.binomialSeries ℝ (-(a : ℝ)))

private theorem dimerGammaFactor_eq_pow (a : ℕ) (w : ℝ) :
    dimerGammaFactor a w = dimerGeometric w ^ a := by
  have h : PowerSeries.rescale (-w) (PowerSeries.binomialSeries ℝ (a : ℝ)) = dimerLinear w ^ a := by
    rw [PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, PowerSeries.rescale_X,
      map_neg, neg_mul, dimerLinear, sub_eq_add_neg]
  have hGamma : dimerGammaFactor a w * dimerLinear w ^ a = 1 := by
    rw [← h, dimerGammaFactor, ← map_mul, ← PowerSeries.binomialSeries_add, neg_add_cancel,
      PowerSeries.binomialSeries_zero, map_one]
  have hGeo : dimerLinear w ^ a * dimerGeometric w ^ a = 1 := by
    rw [← mul_pow, dimerLinear_mul_geometric, one_pow]
  calc
    _ = dimerGammaFactor a w * (dimerLinear w ^ a * dimerGeometric w ^ a) := by rw [hGeo, mul_one]
    _ = _ := by rw [← mul_assoc, hGamma, one_mul]

private theorem dimerGammaFactor_derivative {a : ℕ} (ha : 0 < a) (w : ℝ) :
    PowerSeries.derivative (dimerGammaFactor a w) =
      ((a : ℝ⟦X⟧) * (PowerSeries.C w * dimerGeometric w)) * dimerGammaFactor a w := by
  rw [dimerGammaFactor_eq_pow, PowerSeries.derivative_pow, dimerGeometric_derivative]
  have hPow : dimerGeometric w ^ (a - 1) * dimerGeometric w ^ 2 =
      dimerGeometric w ^ a * dimerGeometric w := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  calc
    _ = (a : ℝ⟦X⟧) * PowerSeries.C w * (dimerGeometric w ^ (a - 1) * dimerGeometric w ^ 2) := by ring
    _ = _ := by rw [hPow]; ring

private def dimerGammaSeries (a : ℕ) {m : ℕ} (w : Fin m → ℝ) : ℝ⟦X⟧ :=
  ∏ i, dimerGammaFactor a (w i)

private def dimerPowerSumSeries {m : ℕ} (w : Fin m → ℝ) : ℝ⟦X⟧ :=
  ∑ i, PowerSeries.C (w i) * dimerGeometric (w i)

private theorem dimerGammaSeries_derivative {a : ℕ} (ha : 0 < a) {m : ℕ} (w : Fin m → ℝ) :
    PowerSeries.derivative (dimerGammaSeries a w) =
      (a : ℝ⟦X⟧) * dimerPowerSumSeries w * dimerGammaSeries a w := by
  unfold dimerGammaSeries dimerPowerSumSeries
  generalize (Finset.univ : Finset (Fin m)) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih,
      dimerGammaFactor_derivative ha]
    simp only [smul_eq_mul]
    ring

private theorem coeff_dimerPowerSumSeries {m : ℕ} (w : Fin m → ℝ) (n : ℕ) :
    PowerSeries.coeff n (dimerPowerSumSeries w) = ∑ i, w i ^ (n + 1) := by
  simp only [dimerPowerSumSeries, map_sum, PowerSeries.coeff_C_mul, dimerGeometric, PowerSeries.coeff_mk,
    pow_succ']

private theorem coeff_dimerGammaSeries {a : ℕ} (ha : 0 < a) {m : ℕ} (w : Fin m → ℝ) (n : ℕ) :
    PowerSeries.coeff n (dimerGammaSeries a w) = weightedGammaMoment a w n / n.factorial :=
  weightedGammaMoment_eq_coeff ha w n

/-- The exact conditional Gamma moments can be computed from the
ordinary power sums of the covariance eigenvalues. -/
theorem weightedGammaMoment_powerSum_recurrence {a : ℕ} (ha : 0 < a) {m : ℕ} (w : Fin m → ℝ) (k : ℕ) :
    weightedGammaMoment a w (k + 1) / (k + 1).factorial * (k + 1 : ℝ) =
      (a : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (∑ i, w i ^ (j + 1)) * (weightedGammaMoment a w (k - j) / (k - j).factorial) := by
  have h := congrArg (PowerSeries.coeff k) (dimerGammaSeries_derivative ha w)
  rw [PowerSeries.coeff_derivative, show (a : ℝ⟦X⟧) = PowerSeries.C (a : ℝ) by simp, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (dimerPowerSumSeries w) * PowerSeries.coeff j (dimerGammaSeries a w)) k] at h
  simp_rw [coeff_dimerGammaSeries ha w, coeff_dimerPowerSumSeries] at h
  exact h

/-- For the pair of fixed covariances in the dimer conditional law,
each power sum in the recipient recurrence factors into the corresponding
internal and donor traces. -/
theorem dimerRecipient_tensor_powerSum {D K : ℕ}
    (A : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin K) (Fin K) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n : ℕ) :
    (∑ i : Fin (D * K),
      (hA.eigenvalues (finProdFinEquiv.symm i).1 * hB.eigenvalues (finProdFinEquiv.symm i).2) ^ n) =
      (A ^ n).trace.re * (B ^ n).trace.re := by
  have hEq := Equiv.sum_comp finProdFinEquiv.symm
    (fun i : Fin D × Fin K ↦ (hA.eigenvalues i.1 * hB.eigenvalues i.2) ^ n)
  rw [hEq, Fintype.sum_prod_type, hA.trace_pow_eq_sum_eigenvalues_pow,
    hB.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum, Complex.re_sum]
  rw [Finset.sum_mul]
  simp only [mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (hA.eigenvalues i) ^ n * (hB.eigenvalues j) ^ n =
    (((hA.eigenvalues i : ℝ) : ℂ) ^ n).re * (((hB.eigenvalues j : ℝ) : ℂ) ^ n).re
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

#print axioms weightedGammaMoment_powerSum_recurrence
#print axioms dimerRecipient_tensor_powerSum

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
