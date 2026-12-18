import PEPSProofs.SignedLocalProductReferenceReduction
import PEPSProofs.SignedLocalProductTorusCut

/-! A sufficient deterministic estimate on a single isolated rectangle
for the two conclusions of `thm:signedlocalproducts`. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory Filter Asymptotics
open scoped Topology ENNReal

theorem native_conclusions_of_rectangle (K r : ℕ → ℕ)
    (A : ∀ n : ℕ, nativeTorusSamples (n+1) 2 2 → ℂ)
    (hA₀ : Measurable (A 0))
    (hlocal : ∀ n : ℕ, ∀ [Fact (1 < n+1)], IsLocalSum (K n) (r n) (A n))
    (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hr : (fun n ↦ (r n : ℝ)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ) / Real.log (Real.log ((n+1)^2 : ℕ))))
    (hsmall : (fun n ↦ (K n : ℝ) ^ 2 * ((r n : ℝ) + 1)) =o[atTop]
      (fun n ↦ Real.log ((n+1)^2 : ℕ)))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hrect : ∀ r t : ℕ, 1 ≤ t → RectangleBound r t (tubeRadius d r t)) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real
      {ω | signedLocalRelativeError n (A n) ω < ε}) atTop (𝓝 0)) ∧
      1 ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (signedLocalRelativeError n (A n) ω)
        ∂nativeTorusLaw (n+1) 2 2) atTop := by
  refine native_conclusions_of_reference_comparison K r A hA₀ hlocal hK hr hsmall hd hd' ?_
  intro C hC
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : Fact (1 < n + 1) := ⟨by omega⟩
  have ht := one_le_tubeCount hC (r n) ((n + 1)^2)
  exact comparison_of_rectangle ht (hrect _ _ ht)

end PEPSProofs.SignedLocalProduct
