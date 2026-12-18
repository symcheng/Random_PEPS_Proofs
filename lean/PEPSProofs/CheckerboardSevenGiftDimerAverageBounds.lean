import PEPSProofs.CheckerboardSevenGiftDimerColumns

/-! The dimension-seven dimer with 49 recipient rows, 98 white columns
and one donated direction. These names specialize the reusable
single-donation endpoint without changing its Gaussian law. -/

open Finset MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (radialMajorantQ)

/-- Exact uncentered moments for the singly gifted dimer angle. -/
def singleGiftDimerRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((686 : ℕ).ascFactorial k : ℚ) *
    dimerAveragedBellTable 49 7 98 2 7 k

/-- The fixed-column specialization of the inverse angular estimate. -/
theorem singleGiftDimerAngular_lintegral_le (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerRawMoment j) :
    (∫⁻ z : DimerSpectralSample 49 7 98 2 7,
      ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂dimerSpectralLaw 49 7 98 2 7) ≤
      ENNReal.ofReal (singleGiftDimerAngularUpper raw : ℝ) :=
  singleGiftDimerColumnAngular_lintegral_le (by decide : 7 ≤ 98) raw hRaw

abbrev SingleGiftDimerNativeDraw := SingleGiftDimerColumnNativeDraw 98

abbrev singleGiftDimerNativeLaw : Measure SingleGiftDimerNativeDraw :=
  singleGiftDimerColumnNativeLaw 98

def singleGiftDimerNativeReadout (z : SingleGiftDimerNativeDraw) : ℝ :=
  singleGiftDimerColumnNativeReadout z

/-- Rank-two compression of the actual donated leg. -/
theorem singleGiftDimerNative_compressed_lintegral (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : SingleGiftDimerNativeDraw, f (singleGiftDimerNativeReadout z) ∂singleGiftDimerNativeLaw) =
      ∫⁻ z : DimerSpectralSample 49 7 98 2 7,
        f (singleGiftDimerColumnCompressedReadout z) ∂dimerSpectralLaw 49 7 98 2 7 :=
  singleGiftDimerColumnNative_compressed_lintegral (by decide : 0 < 98) f hf

/-- The original radii have equal shape at this endpoint. -/
theorem singleGiftDimerNative_inverse_factor :
    (∫⁻ z : SingleGiftDimerNativeDraw,
        ENNReal.ofReal (singleGiftDimerNativeReadout z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerNativeLaw) =
      singleGiftDimerRadius 686 * singleGiftDimerRadius 686 *
        ∫⁻ z : DimerSpectralSample 49 7 98 2 7,
          ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂dimerSpectralLaw 49 7 98 2 7 :=
  singleGiftDimerColumnNative_inverse_factor (by decide : 7 ≤ 98)

/-- The analytic endpoint from any exact raw table and its rational
cubed comparison at the manuscript's `(49,98,1)` endpoint. -/
theorem singleGiftDimerNative_inverse_endpoint_of_table (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16, raw j = singleGiftDimerRawMoment j)
    (hNumeric : radialMajorantQ 686 ^ 2 * singleGiftDimerAngularUpper raw ^ 3 ≤
      checkerboardSevenInverseEndpoint (.inr (.inr (1, 1))) 1 ^ 3) :
    (∫⁻ z : SingleGiftDimerNativeDraw,
        ENNReal.ofReal (singleGiftDimerNativeReadout z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerNativeLaw) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (1, 1))) 1 : ℝ) := by
  refine singleGiftDimerColumnNative_inverse_endpoint_of_table (by decide : 7 ≤ 98) raw hRaw
    (by decide +kernel) ?_
  simpa only [show 7 * 98 = 686 by decide, pow_two] using hNumeric

/-- The native readout pairs the raw white covariance with the original
donated density and divides the resulting probe by seven. -/
theorem singleGiftDimerNativeReadout_eq_probe_div_seven :
    ∀ᵐ z : SingleGiftDimerNativeDraw ∂singleGiftDimerNativeLaw,
      singleGiftDimerNativeReadout z =
        gaussianProbeTrace (gaussianProbeMatrix z.1.1 ⊗ₖ donorDensity z.1.2) z.2 / 7 :=
  singleGiftDimerColumnNativeReadout_eq_probe_div_seven (by decide : 0 < 98)

theorem singleGiftDimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (1, 1))) 1 = 10164311 / 10 ^ 7 := by
  decide +kernel

#print axioms inverse_eightThird_le_taylor_eight
#print axioms singleGiftDimerNativeReadout_eq_probe_div_seven
#print axioms singleGiftDimer_endpoint_value
#print axioms singleGiftDimerNative_compressed_lintegral
#print axioms singleGiftDimerNative_inverse_factor
#print axioms singleGiftDimerNative_inverse_endpoint_of_table
#print axioms singleGiftDimerAngular_lintegral_le

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
