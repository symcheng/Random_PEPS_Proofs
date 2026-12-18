import PEPSProofs.SignedLocalProductCoordinates
import PEPSProofs.SignedLocalProductGaussianCube

/-! Uniform lower bounds for the original circular complex Gaussian site law.
The constant is independent of the reference array and of the tube size. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory QICLean.ComplexGaussian

/-- The two real coordinates per complex entry yield exponent 64. -/
theorem siteBall_mass_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I], Fintype.card I = 32 →
      ∀ z : I → ℂ, (∀ i, ‖z i‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (c * δ) ^ 64 ≤ (law I).real (siteBall z (δ ^ 2)) := by
  obtain ⟨c, hc, hcub⟩ := stdGaussian_cube_lower
  refine ⟨c / 8, by positivity, ?_⟩
  intro I inst hI z hz δ hδ hδ₁
  have h := hcub (I × Fin 2) (siteCenter z) (siteCenter_bound hz) (δ / 8)
    (by positivity) (by linarith)
  rw [Fintype.card_prod, hI, Fintype.card_fin, show c * (δ / 8) = c / 8 * δ by ring] at h
  exact h.trans (measureReal_mono (μ := law I) (cube_subset_siteBall hI z δ))

/-- Probability of matching all sites in a specified block. Entries can
have different centers. The other sites have no restrictions. -/
theorem block_mass_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (V I : Type) [Fintype V] [Fintype I], Fintype.card I = 32 →
      ∀ (S : Finset V) (z : V → I → ℂ), (∀ v ∈ S, ∀ i, ‖z v i‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ((c * δ) ^ 64) ^ S.card ≤
          (Measure.pi fun _ : V ↦ law I).real ((S : Set V).pi fun v ↦ siteBall (z v) (δ ^ 2)) := by
  obtain ⟨c, hc, hs⟩ := siteBall_mass_lower
  refine ⟨c, hc, ?_⟩
  intro V I _ _ hI S z hz δ hδ hδ₁
  rw [measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun v hv ↦ hs I hI _ (hz v hv) δ hδ hδ₁)

end PEPSProofs.SignedLocalProduct
