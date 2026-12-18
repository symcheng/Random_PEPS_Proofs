import PEPSProofs.CheckerboardSevenTracedMixed
import PEPSProofs.CheckerboardSevenGiftDimer14SmallRecipientEndpoint
import PEPSProofs.CheckerboardSevenGiftDimer98SmallRecipientEndpoint
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientEndpoint
import PEPSProofs.CheckerboardSevenGiftDimerNarrowEndpoint
import PEPSProofs.CheckerboardSevenGiftDimerAverageEndpoint
import PEPSProofs.CheckerboardSevenGiftDimerWideEndpoint
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonor14Endpoint
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonor98Endpoint
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorWideEndpoint

/-! Pair all 27 independent-input Gaussian costs before applying the conditional transfer. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

open CheckerboardSeven (operationCharge)

theorem mixed_gifts : MixedGifts := by
  intro i j h hp hh
  change h ≤ 1 * (4 - (i.val + 1) - 1) at hh
  have hi : i.val ≤ 1 := by omega
  have h₂ : h ≤ 2 := by omega
  interval_cases h
  · have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> fin_cases j
    · exact narrowSevenRowDimerNative_inverse_endpoint
    · exact smallRecipient98DimerNative_inverse_endpoint
    · exact smallRecipientDimerNative_inverse_endpoint
    · exact narrowSingleGiftDimerNative_inverse_endpoint
    · exact singleGiftDimerNative_inverse_endpoint
    · exact wideSingleGiftDimerNative_inverse_endpoint
  · have hi' : i = 0 := by omega
    subst i
    fin_cases j
    · exact twoDonor14DimerNative_inverse_endpoint
    · exact twoDonor98DimerNative_inverse_endpoint
    · exact twoDonorWideDimerNative_inverse_endpoint

theorem mixed_bound (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity) :
    nativeMixed b h ≤ ENNReal.ofReal (checkerboardSevenInverseEndpoint b h : ℝ) := by
  exact mixed_of_gifts mixed_gifts b hh

theorem joint_native_price (b : CheckerboardSevenBlock) {h : ℕ} (hh : h ≤ b.capacity) :
    nativeMixed b h ^ (3 / 8 : ℝ) * nativeTrace b h ^ (3 / 8 : ℝ) ≤
      ENNReal.ofReal (Real.exp (operationCharge b h : ℝ)) := by
  exact paired_of_gifts mixed_gifts b hh

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
