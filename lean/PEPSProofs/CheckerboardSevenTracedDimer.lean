import PEPSProofs.CheckerboardSevenTracedBeta
import PEPSProofs.CheckerboardSevenTracedRaw
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorRadial
import PEPSProofs.CheckerboardSevenBondCharge

/-! The native 14-by-14 traced dimer with one or two independent donated densities.
The comparison here is for the original Gaussian law before any cut transfer. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

theorem one_angle :
    (∫⁻ z, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂dimerSpectralLaw 14 7 14 2 7) ≤
      ENNReal.ofReal (upper oneRaw : ℝ) := by
  apply angular_bound measurable_dimerSpectralAngle one_pos oneRaw one_moment _ one_six
  intro k hk
  interval_cases k <;> decide +kernel

theorem two_angle :
    (∫⁻ z, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂twoDonorDimerLaw 14 14) ≤
      ENNReal.ofReal (upper twoRaw : ℝ) := by
  refine angular_bound measurable_twoDonorDimerSpectralAngle
    (twoDonorDimerSpectralAngle_pos_ae (by decide : 0 < 14) (by decide : 0 < 14))
    twoRaw two_moment ?_ two_six
  intro k hk
  interval_cases k <;> decide +kernel

theorem one_native :
    (∫⁻ z, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ)))
      ∂singleGiftDimerNativeLawWithRows 14 14) ≤ ENNReal.ofReal ((110515 / 100000 : ℚ) : ℝ) := by
  exact singleGiftDimerNative_inverse_le_of_angle (by decide : 0 < 14) (by decide : 2 ≤ 14)
    (u := upper oneRaw) (by decide +kernel) (by decide +kernel) one_angle (by decide +kernel)

theorem two_native :
    (∫⁻ z, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ)))
      ∂twoDonorDimerNativeLaw 14 14) ≤ ENNReal.ofReal ((1083511 / 1000000 : ℚ) : ℝ) := by
  exact twoDonorDimerNative_inverse_le_of_angle (by decide : 0 < 14) (by decide : 2 ≤ 14)
    (u := upper twoRaw) (by decide +kernel) (by decide +kernel) two_angle (by decide +kernel)

theorem one_target (i j : Fin 3) :
    (∫⁻ z, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ)))
      ∂singleGiftDimerNativeLawWithRows 14 14) ≤
      ENNReal.ofReal (CheckerboardSeven.tracedTarget (.inr (.inr (i, j))) 1 : ℝ) := by
  refine one_native.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
  change (110515 / 100000 : ℚ) ≤ 11253678 / 10000000
  decide +kernel

theorem two_target (i j : Fin 3) :
    (∫⁻ z, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ)))
      ∂twoDonorDimerNativeLaw 14 14) ≤
      ENNReal.ofReal (CheckerboardSeven.tracedTarget (.inr (.inr (i, j))) 2 : ℝ) := by
  refine two_native.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
  change (1083511 / 1000000 : ℚ) ≤ 10849061 / 10000000
  decide +kernel

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
