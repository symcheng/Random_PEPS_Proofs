import PEPSProofs.SignedLocalProductTubeEvent

/-! The original torus theorem conditional only on the geometric Gram
comparison for the specified arrays. Both conclusions use the same test. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory Filter Asymptotics
open scoped Topology ENNReal

theorem native_conclusions_of_reference_comparison (K r : ℕ → ℕ)
    (A : ∀ n : ℕ, nativeTorusSamples (n+1) 2 2 → ℂ)
    (hA₀ : Measurable (A 0))
    (hlocal : ∀ n : ℕ, ∀ [Fact (1 < n+1)], IsLocalSum (K n) (r n) (A n))
    (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hr : (fun n ↦ (r n : ℝ)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ) / Real.log (Real.log ((n+1)^2 : ℕ))))
    (hsmall : (fun n ↦ (K n : ℝ) ^ 2 * ((r n : ℝ) + 1)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ)))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hgram : ∀ C : ℝ, 1 ≤ C → ∀ᶠ n in atTop,
      let t := tubeCount C (r n) ((n+1)^2)
      let δ := tubeRadius d (r n) t
      TubeGramComparison t (r n) (n+1) (δ ^ 2) (referenceCore (r n) (n+1) δ)) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real
      {ω | signedLocalRelativeError n (A n) ω < ε}) atTop (𝓝 0)) ∧
      1 ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (signedLocalRelativeError n (A n) ω)
        ∂nativeTorusLaw (n+1) 2 2) atTop := by
  obtain ⟨C, hC, hprob⟩ := reference_mass_lower hd hd'
  let δ (n : ℕ) := tubeRadius d (r n) (tubeCount C (r n) ((n+1)^2))
  refine native_conclusions_of_packed_comparison K r A hA₀ hlocal hK hr hsmall hC
    (fun n ↦ δ n ^ 2) (fun n ↦ referenceCore (r n) (n+1) (δ n)) ?_ ?_ ?_ (hgram C hC)
  · exact Eventually.of_forall fun n ↦ measurableSet_referenceCore (δ n)
  · exact Eventually.of_forall fun n ↦ readsInterior_referenceCore _ _ _
  · exact Eventually.of_forall fun n ↦ hprob _ _ _

end PEPSProofs.SignedLocalProduct
