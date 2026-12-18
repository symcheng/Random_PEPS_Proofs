import PEPSProofs.CheckerboardSixDimerAngles
import PEPSProofs.CheckerboardSevenDimerEndpoints

/-! Both Gamma radii for the projected six-row dimer. The shortest shape
needs just six recurrence steps before the analytic majorant suffices. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenDimerCertificate (radialMajorantQ radialMajorantQ_cast)

/-- Rounded upper bounds in the shifted-angle certificate. Only shapes
selected by the two sides of a six-row dimer use this table. -/
def sixDimerRadiusQ : ℕ → ℚ
  | 36 => 1150232914708 / 10^12
  | 72 => 1071349150560 / 10^12
  | 108 => 1046777597212 / 10^12
  | 144 => 1034793948832 / 10^12
  | 648 => 1007585664462 / 10^12
  | 864 => 1005681578143 / 10^12
  | 3888 => 1001258700590 / 10^12
  | 5184 => 1000943847234 / 10^12
  | _ => 0

private def transportedCube (n t : ℕ) : ℚ :=
  ((n : ℚ) / (n + t)) ^ 8 *
    (∏ i ∈ Finset.range t, ((n : ℚ) + i) / (n + i - 8 / 3 : ℚ)) ^ 3 *
    radialMajorantQ (n + t)

private theorem radius_cube_le {n : ℕ} (hn : 14 ≤ n) (t : ℕ) :
    checkerboardSevenRadialMoment n (8 / 3) ^ 3 ≤ (transportedCube n t : ℝ) := by
  have h : (14 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (8 / 3 : ℝ) < n := by linarith
  have hr : 0 ≤ (n : ℝ) / (n + t) := by positivity
  rw [checkerboardSeven_radial_transport (by norm_num) hs t, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hr, show (8 / 3 : ℝ) * (↑(3 : ℕ)) = ↑(8 : ℕ) by norm_num,
    Real.rpow_natCast]
  unfold transportedCube checkerboardSevenShapeTransport
  rw [Rat.cast_mul, radialMajorantQ_cast, Nat.cast_add]
  push_cast
  apply mul_le_mul_of_nonneg_left (checkerboardSeven_radial_cube_le_majorant (by linarith))
  refine mul_nonneg (by positivity) (pow_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) _)
  exact div_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])

private def radiusCheck (n : ℕ) : Prop :=
  14 ≤ n ∧ 0 ≤ sixDimerRadiusQ n ∧
    transportedCube n (if n = 36 then 6 else 0) ≤ sixDimerRadiusQ n ^ 3

private instance (n : ℕ) : Decidable (radiusCheck n) := by unfold radiusCheck; infer_instance

set_option maxHeartbeats 2000000 in
private theorem radius_checked :
    (∀ g : Fin 3, radiusCheck (36 * 2 ^ g.val)) ∧
    (∀ (p : Fin 2) (j : Fin 3), radiusCheck (6 * ((3 + p.val) * 6 ^ (j.val + 1)))) := by
  decide +kernel

private theorem radius_le {n : ℕ} (hn : radiusCheck n) :
    checkerboardSevenRadialMoment n (8 / 3) ≤ (sixDimerRadiusQ n : ℝ) := by
  have hc := (radius_cube_le hn.1 (if n = 36 then 6 else 0)).trans
    (Rat.cast_le (K := ℝ).mpr hn.2.2)
  rw [Rat.cast_pow] at hc
  by_contra! h
  exact hc.not_gt (pow_lt_pow_left₀ h (Rat.cast_nonneg.mpr hn.2.1) (by decide : 3 ≠ 0))

/-- The full price includes both independent radial moments. -/
def sixDimerInverseQ (p : Fin 2) (j g : Fin 3) : ℚ :=
  let b := (3 + p.val) * 6 ^ (j.val + 1)
  sixDimerRadiusQ (36 * 2 ^ g.val) * sixDimerRadiusQ (6 * b) * (sixDimerRow p j g).target

/-- Product bound before identifying the original (uncompressed) Gaussian law. -/
theorem sixDimer_radial_angle (p : Fin 2) (j g : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    ENNReal.ofReal (checkerboardSevenRadialMoment (36 * 2 ^ g.val : ℕ) (8 / 3)) *
      ENNReal.ofReal (checkerboardSevenRadialMoment (6 * b : ℕ) (8 / 3)) *
      (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 g) ≤
        ENNReal.ofReal (sixDimerInverseQ p j g : ℝ) := by
  have hA := radius_checked.1 g
  have hB := radius_checked.2 p j
  have ha := ENNReal.ofReal_le_ofReal (radius_le hA)
  have hb := ENNReal.ofReal_le_ofReal (radius_le hB)
  refine (mul_le_mul' (mul_le_mul' ha hb) (sixDimer_angle p j g)).trans ?_
  have h₁ := Rat.cast_nonneg (K := ℝ) |>.mpr hA.2.1
  have h₂ := Rat.cast_nonneg (K := ℝ) |>.mpr hB.2.1
  simp only [sixDimerInverseQ, Rat.cast_mul, ENNReal.ofReal_mul (mul_nonneg h₁ h₂),
    ENNReal.ofReal_mul h₁, le_refl]

/-- Without gifts the two Gaussian matrices are the original independent draws. -/
theorem sixDimer_zero_inverse (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (∫⁻ z : Sample (Fin 6 × Fin 6) × Sample (Fin b × Fin 6),
      ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3 : ℝ)))
      ∂(law (Fin 6 × Fin 6)).prod (law (Fin b × Fin 6))) ≤
      ENNReal.ofReal (sixDimerInverseQ p j 0 : ℝ) := by
  intro b
  have hn : 14 ≤ 6 * b := (radius_checked.2 p j).1
  have hb : (8 / 3 : ℝ) < (b * 6 : ℕ) := by
    rw [Nat.mul_comm]
    linarith [show (14 : ℝ) ≤ (6 * b : ℕ) by exact_mod_cast hn]
  rw [checkerboardSeven_dimer_inverse_factor (by decide) (by norm_num) hb, Nat.mul_comm b 6]
  have h := sixDimer_radial_angle p j 0
  have hm : Measurable (fun z : Sample (Fin b × Fin 6) × Sample (Fin 6 × Fin 6) ↦
      gaussianWishartAngular z.2 z.1 / ((1 : ℚ) : ℝ)) :=
    (measurable_gaussianWishartAngular.comp measurable_swap).div_const _
  have hf : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(8 / 3 : ℝ)))) :=
    (measurable_id'.pow_const _).ennreal_ofReal
  dsimp only at h
  rw [sixDimerShiftLaw, lintegral_map hf hm] at h
  simp only [Rat.cast_one, div_one] at h
  rw [← lintegral_prod_swap]
  exact h

end PEPSProofs.ReadoutBorn
