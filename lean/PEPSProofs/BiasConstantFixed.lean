import PEPSProofs.BiasConstantFrontBound

/-! The fixed-bias theorem via a direct torus count and the marked Wick identity. -/

open SimpleGraph PEPSProofs.ReadoutBorn

noncomputable section

namespace PEPSProofs.BiasConstant

theorem sizeEstimate : SizeEstimate := by
  exact sizeEstimate_of_front fun _ _ _ _ hm ↦ Front.frontBound hm

/-- `bias:thm:constant` (p = D = 2). The same constant works for every size,
complex mean, positive noise scale and pair of accuracies in the stated range. -/
theorem fixed_bias :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  exact fixed_bias_of_wick_and_size PartialSpin.model.rootCost_pos partial_wick_estimate
    sizeEstimate

end PEPSProofs.BiasConstant
