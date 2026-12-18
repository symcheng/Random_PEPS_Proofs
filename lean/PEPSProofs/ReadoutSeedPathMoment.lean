import PEPSProofs.ReadoutSeedBareMoment

/-! Uniform inverse fourth moment for the Gaussian three-site path with
arbitrary fixed unit exterior purification. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

def bareSeedPathMoment (D : ℕ) : ℝ≥0∞ :=
  ∫⁻ w : (EuclideanSpace ℂ (SeedPathLeaf D) × EuclideanSpace ℂ (SeedPathLeaf D)) ×
      EuclideanSpace ℂ (SeedPathCenter D),
    seedInverseFourth (‖bareSeedPathVector w.1.1 w.2 w.1.2‖ ^ 2)
    ∂((stdGaussian (EuclideanSpace ℂ (SeedPathLeaf D))).prod (stdGaussian (EuclideanSpace ℂ (SeedPathLeaf D)))).prod
      (stdGaussian (EuclideanSpace ℂ (SeedPathCenter D)))

theorem seedPathMoment_pure {D : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (ψ : EuclideanSpace ℂ (PUnit.{1} × (PUnit.{1} × (PUnit.{1} × R)))) (hψ : ‖ψ‖ = 1) :
    seedTripleMoment ψ (seedPathKernel (D := D)) = bareSeedPathMoment D := by
  let X := EuclideanSpace ℂ (SeedPathLeaf D)
  let Y := EuclideanSpace ℂ (SeedPathCenter D)
  let μ := stdGaussian X
  let ν := stdGaussian Y
  have hSwap : MeasurePreserving (fun w : (X × X) × Y ↦ ((w.2, w.1.2), w.1.1))
      ((μ.prod μ).prod ν) ((ν.prod μ).prod μ) := by
    have h := (measurePreserving_prodAssoc ν μ μ).symm
      (MeasurableEquiv.prodAssoc : (Y × X) × X ≃ᵐ Y × X × X)
    exact h.comp (((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp Measure.measurePreserving_swap)
  have hPad := (seedPadding_measurePreserving (I := SeedPathCenter D)).prod
    (seedPadding_measurePreserving (I := SeedPathLeaf D))
  have h := (hPad.prod (seedPadding_measurePreserving (I := SeedPathLeaf D))).comp hSwap
  unfold seedTripleMoment bareSeedPathMoment
  rw [← h.lintegral_comp (seedTripleMoment_integrand_measurable ψ seedPathKernel)]
  refine lintegral_congr fun w ↦ ?_
  change seedInverseFourth (‖seedTripleVector ψ.ofLp seedPathKernel
    (seedPadding w.1.1) (seedPadding w.2) (seedPadding w.1.2)‖ ^ 2) = _
  rw [seedPathKernel_pure_energy ψ hψ]

/-- This is the original three-site seed estimate in its exterior-register
form, before multiplying by the deterministic normalization factor.
The upper bound is independent of the exterior vector and its dimension. -/
theorem seedPathMoment_arbitraryExterior_finite
    {E F H R : Type*} [Fintype E] [Fintype F] [Fintype H] [Fintype R]
    [DecidableEq E] [DecidableEq F] [DecidableEq H] [DecidableEq R]
    {n : ℕ} (hn : 4 < n) (ψ : EuclideanSpace ℂ (E × (F × (H × R)))) (hψ : ‖ψ‖ = 1) :
    seedTripleMoment ψ (seedPathKernel (D := n + 1)) < ∞ := by
  refine (seedTripleMoment_three_sites_bound ψ hψ seedPathKernel (bareSeedPathMoment (n + 1))
    (fun φ hφ ↦ (seedPathMoment_pure φ hφ).le)).trans_lt ?_
  exact bareSeedPath_extended_finite hn

end PEPSProofs.ReadoutBorn
