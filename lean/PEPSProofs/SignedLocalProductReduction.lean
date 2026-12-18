import PEPSProofs.SignedLocalProductScarcity
import PEPSProofs.SignedLocalProductTransfer

/-! Reduction of `thm:signedlocalproducts` to the geometric and Gaussian
inputs of `app:separatortubes`. Here L = n + 1 and N = L². -/

namespace PEPSProofs.SignedLocalProduct

open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- The two conclusions on the original Gaussian law. The hypotheses on
`good` and `htables` must be proved for a concrete tube construction
before this gives the unconditional theorem in the paper. -/
theorem native_conclusions_of_tubes (K r : ℕ → ℕ)
    (A : ∀ n : ℕ, nativeTorusSamples (n+1) 2 2 → ℂ)
    (hA₀ : Measurable (A 0))
    (hlocal : ∀ n : ℕ, ∀ [Fact (1 < n+1)], IsLocalSum (K n) (r n) (A n))
    (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hr : (fun n ↦ (r n : ℝ)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ) / Real.log (Real.log ((n+1)^2 : ℕ))))
    (hsmall : (fun n ↦ (K n : ℝ) ^ 2 * ((r n : ℝ) + 1)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ)))
    {C : ℝ} (hC : 1 ≤ C)
    (good : ∀ n : ℕ, Fin (tubePacking (r n) (n+1)) → Set (nativeTorusSamples (n+1) 2 2))
    (hmeas : ∀ᶠ n in atTop, ∀ j, MeasurableSet (good n j))
    (hindep : ∀ᶠ n in atTop, Pairwise fun j k ↦
      IndepSet (good n j) (good n k) (nativeTorusLaw (n+1) 2 2))
    (hprob : ∀ᶠ n in atTop, ∀ j,
      tubeProbability C (r n) (tubeCount C (r n) ((n+1)^2)) ≤
        (nativeTorusLaw (n+1) 2 2).real (good n j))
    (htables : ∀ᶠ n in atTop, ∀ [Fact (1 < n+1)],
      HasTubeTables (tubeCount C (r n) ((n+1)^2)) (r n)
        {ω | goodTubeCount (good n) ω < (tubeCount C (r n) ((n+1)^2) : ℝ)}) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real
      {ω | signedLocalRelativeError n (A n) ω < ε}) atTop (𝓝 0)) ∧
      1 ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (signedLocalRelativeError n (A n) ω)
        ∂nativeTorusLaw (n+1) 2 2) atTop := by
  have hm : ∀ n, Measurable (A n) := by
    rintro (_ | n)
    · exact hA₀
    · let inst : Fact (1 < n+1+1) := ⟨by omega⟩
      exact (hlocal (n+1)).measurable
  obtain ⟨ht, hminor⟩ := tubeCount_growth K r (fun n ↦ (n+1)^2) hC hK hsmall
  obtain ⟨hb, hrare⟩ := too_few_tubes (fun n ↦ nativeTorusLaw (n+1) 2 2) r
    (fun n ↦ n+1) hC (tendsto_add_atTop_nat 1) hr good hmeas hindep hprob
  have hs := fun (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) ↦
    native_success_of_tables K (fun n ↦ tubeCount C (r n) ((n+1)^2)) r A _
      ht hminor hb hrare hlocal htables hε hε'
  exact ⟨hs, signedLocal_native_mean_liminf A hm hs⟩

end PEPSProofs.SignedLocalProduct
