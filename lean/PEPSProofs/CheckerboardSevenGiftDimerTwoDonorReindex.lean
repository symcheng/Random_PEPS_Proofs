import PEPSProofs.CheckerboardSevenGiftDimerRecipient
import PEPSProofs.BornClosedProbeMoments

/-! Gaussian relabeling identifies the product index of the compressed
recipient with the two useful groupings of the virtual legs. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

theorem recipientAngle_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {a : ℕ} (e : I ≃ J) (τ : Matrix I I ℂ)
    (x : Sample (Fin a × I)) :
    recipientAngle (τ.submatrix e.symm e.symm) (reindexSample ((Equiv.refl (Fin a)).prodCongr e) x) =
      recipientAngle τ x := by
  have hOne := gaussianProbeTrace_reindex e (1 : Matrix I I ℂ) x
  rw [Matrix.submatrix_one_equiv] at hOne
  unfold recipientAngle gaussianWishartNormalizedProbe
  rw [← Fintype.card_congr e, gaussianProbeTrace_reindex e τ x, hOne]

/-- Relabeling the covariance and Gaussian probe preserves the angular
law, including its positive and negative moments. -/
theorem recipientAngle_reindex_lintegral {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {a : ℕ} (e : I ≃ J) (τ : Matrix I I ℂ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Sample (Fin a × I), f (recipientAngle τ x) ∂law (Fin a × I)) =
      ∫⁻ x : Sample (Fin a × J), f (recipientAngle (τ.submatrix e.symm e.symm) x) ∂law (Fin a × J) := by
  let τ' := τ.submatrix e.symm e.symm
  let F (x : Sample (Fin a × J)) := f (recipientAngle τ' x)
  have hF : Measurable F :=
    hf.comp (((measurable_gaussianProbeTrace τ').div (measurable_gaussianProbeTrace 1)).const_mul _)
  have hPres := reindexSample_measurePreserving ((Equiv.refl (Fin a)).prodCongr e)
  refine (lintegral_congr fun x ↦ ?_).trans (hPres.lintegral_comp hF)
  exact congrArg f (recipientAngle_reindex e τ x).symm

#print axioms recipientAngle_reindex_lintegral

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
