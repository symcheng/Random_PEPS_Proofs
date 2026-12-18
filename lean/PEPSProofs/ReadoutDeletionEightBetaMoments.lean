import PEPSProofs.ReadoutDeletionEightWishartDiagonal
import Mathlib.Tactic.FieldSimp

/-! Closed beta inverse moments for the Gaussian dimer comparison,
obtained by a finite Vandermonde recurrence for Gamma factors. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

private def gammaPairSum (m : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (Real.Gamma (a - j) * Real.Gamma (b + j))

private theorem gammaPairSum_succ (m : ℕ) (a b : ℝ) :
    gammaPairSum (m + 1) a b = gammaPairSum m a b + gammaPairSum m (a - 1) (b + 1) := by
  unfold gammaPairSum
  rw [Finset.sum_choose_succ_mul (fun i _ ↦ Real.Gamma (a - (i : ℝ)) * Real.Gamma (b + i))]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf

private theorem gammaPairSum_eq (m : ℕ) {a b : ℝ} (ha : (m : ℝ) < a) (hb : 0 < b) :
    gammaPairSum m a b = Real.Gamma (a - m) * Real.Gamma b *
      Real.Gamma (a + b) / Real.Gamma (a + b - m) := by
  induction m generalizing a b with
  | zero =>
    have hG := (Real.Gamma_pos_of_pos (show 0 < a + b by linarith)).ne'
    simp [gammaPairSum, hG]
  | succ m ih =>
    rw [gammaPairSum_succ, ih (by push_cast at ha; linarith) hb,
      ih (a := a - 1) (b := b + 1) (by push_cast at ha; linarith) (by linarith)]
    let c := a - (m : ℝ) - 1
    let z := a + b - (m : ℝ) - 1
    have hc : 0 < c := by unfold c; push_cast at ha; linarith
    have hz : 0 < z := by unfold z; push_cast at ha; linarith
    have hGa : Real.Gamma (a - m) = c * Real.Gamma c := by
      rw [show a - (m : ℝ) = c + 1 by unfold c; ring, Real.Gamma_add_one hc.ne']
    have hGab : Real.Gamma (a + b - m) = z * Real.Gamma z := by
      rw [show a + b - (m : ℝ) = z + 1 by unfold z; ring, Real.Gamma_add_one hz.ne']
    have hGb := Real.Gamma_add_one hb.ne'
    push_cast
    rw [hGa, hGab, hGb, show a - 1 - (m : ℝ) = c by unfold c; ring,
      show a - 1 + (b + 1) = a + b by ring, hGab,
      show a - ((m : ℝ) + 1) = c by unfold c; ring,
      show a + b - ((m : ℝ) + 1) = z by unfold z; ring]
    have hcz : c + b = z := by unfold c z; ring
    field_simp [hz.ne', (Real.Gamma_pos_of_pos hz).ne']
    rw [← hcz]

private theorem betaInverseMoment_expand (m : ℕ) {a b : ℝ} (ha : (m : ℝ) < a) (hb : 0 < b) :
    (∑ j ∈ Finset.range (m + 1), ENNReal.ofReal ((m.choose j : ℝ) *
      (Real.Gamma (a - j) / Real.Gamma a) * (Real.Gamma (b + j) / Real.Gamma b))) =
      ENNReal.ofReal (Real.Gamma (a - m) * Real.Gamma (a + b) /
        (Real.Gamma a * Real.Gamma (a + b - m))) := by
  have ha' : 0 < a := (Nat.cast_nonneg m).trans_lt ha
  have hna : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
  have hnb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hnn (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      0 ≤ (m.choose j : ℝ) * (Real.Gamma (a - j) / Real.Gamma a) * (Real.Gamma (b + j) / Real.Gamma b) := by
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    positivity [Real.Gamma_pos_of_pos (sub_pos.mpr (hjm.trans_lt ha)),
      Real.Gamma_pos_of_pos (hb.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg j))),
      Real.Gamma_pos_of_pos ha', Real.Gamma_pos_of_pos hb]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  have hSum : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
      (Real.Gamma (a - j) / Real.Gamma a) * (Real.Gamma (b + j) / Real.Gamma b)) =
      gammaPairSum m a b / (Real.Gamma a * Real.Gamma b) := by
    rw [gammaPairSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hna, hnb]
  rw [hSum, gammaPairSum_eq m ha hb]
  field_simp [hna, hnb, (Real.Gamma_pos_of_pos (show 0 < a + b - m by linarith)).ne']

/-- The exact beta inverse moment of the quotient of the first
Gamma variable by their sum. -/
theorem readoutGammaRatio_inverse_nat_exact {a b : ℝ} {m : ℕ} (ha : (m : ℝ) < a) (hb : 0 < b) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((z.1 / (z.1 + z.2)) ^ (-(m : ℝ)))
      ∂(gammaMeasure a 1).prod (gammaMeasure b 1)) =
      ENNReal.ofReal (Real.Gamma (a - m) * Real.Gamma (a + b) /
        (Real.Gamma a * Real.Gamma (a + b - m))) :=
  (readoutGammaRatio_inverse_nat_lintegral ha hb).trans (betaInverseMoment_expand m ha hb)

/-- Pairing a normalized Gaussian Wishart with a fixed trace-one
positive matrix has inverse moments dominated by the Beta diagonal
law, at every integer order below the row count. -/
theorem gaussianWishartNormalizedProbe_inverse_beta_le {I : Type*} [Fintype I] [DecidableEq I]
    {p m : ℕ} (hp : m < p) (hI : 1 < Fintype.card I) (τ : Matrix I I ℂ)
    (hτ : τ.PosSemidef) (htrace : τ.trace = 1) :
    (∫⁻ x, ENNReal.ofReal (gaussianWishartNormalizedProbe (p := p) τ x ^ (-(m : ℝ))) ∂law (Fin p × I)) ≤
      ENNReal.ofReal (Real.Gamma ((p : ℝ) - m) * Real.Gamma (p * Fintype.card I : ℕ) /
        (Real.Gamma p * Real.Gamma ((p * Fintype.card I : ℕ) - (m : ℝ)))) := by
  have ha : (m : ℝ) < p := by exact_mod_cast hp
  have hb : 0 < ((p * (Fintype.card I - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < p) (by omega : 0 < Fintype.card I - 1)
  have hDimensions : (p : ℝ) + ((p * (Fintype.card I - 1) : ℕ) : ℝ) =
      ((p * Fintype.card I : ℕ) : ℝ) := by
    exact_mod_cast (show p + p * (Fintype.card I - 1) = p * Fintype.card I by
      calc
        _ = p * (1 + (Fintype.card I - 1)) := by rw [Nat.mul_add, Nat.mul_one]
        _ = _ := by congr 1; omega)
  refine (gaussianWishartNormalizedProbe_inverse_nat_le hp hI τ hτ htrace).trans_eq ?_
  rw [betaInverseMoment_expand m ha hb, hDimensions]

end PEPSProofs.ReadoutBorn
