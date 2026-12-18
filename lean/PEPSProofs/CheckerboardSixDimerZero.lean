import PEPSProofs.CheckerboardSixDimerTable

/-! No-gift six-row dimers. The existing dimension-six partition sum
computes every ordinary moment, so these six angular bounds have no
remaining moment hypotheses. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open EightDimerCertificate (angularMoment dimerAngle_positive_integral)

theorem sixDimer_zero_raw {b : ℕ} (hb : 6 ≤ b) (k : ℕ) :
    (∫ t, t ^ k ∂sixDimerShiftLaw b 1 0) = ((6 ^ k * angularMoment 6 b k : ℚ) : ℝ) := by
  have hm : Measurable (fun z : Sample (Fin b × Fin 6) × Sample (Fin 6 × Fin 6) ↦
      gaussianWishartAngular z.2 z.1 / ((1 : ℚ) : ℝ)) :=
    (measurable_gaussianWishartAngular.comp measurable_swap).div_const _
  rw [sixDimerShiftLaw, integral_map hm.aemeasurable (by fun_prop)]
  simp only [Rat.cast_one, div_one, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  rw [← (dimerAngle_positive_integral le_rfl hb k).2, ← integral_const_mul]
  let f (z : Sample (Fin 6 × Fin 6) × Sample (Fin b × Fin 6)) := gaussianWishartAngular z.1 z.2 ^ k
  refine (integral_prod_swap (μ := law (Fin 6 × Fin 6)) (ν := law (Fin b × Fin 6)) f).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [f]
  rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem sixDimer_zero_table : ∀ (p : Fin 2) (j : Fin 3) (k : Fin 25),
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    6 ^ k.val * angularMoment 6 b k.val = (sixDimerRow p j 0).raw k.val := by
  decide +kernel

/-- Unconditional angular estimate for all six undonated dimers. -/
theorem sixDimer_zero_angle (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 0) ≤
      ENNReal.ofReal ((sixDimerRow p j 0).target : ℝ) := by
  intro b
  have hb : 6 ≤ b := by
    have h : 3 * 6 ^ 1 ≤ b :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  apply sixDimerAngle_of_raw p j 0
  intro k _ hk
  rw [sixDimer_zero_raw hb]
  exact congrArg (fun q : ℚ ↦ (q : ℝ)) (sixDimer_zero_table p j ⟨k, by omega⟩)

end PEPSProofs.ReadoutBorn
