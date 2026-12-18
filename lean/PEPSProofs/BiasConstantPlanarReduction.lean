import PEPSProofs.BiasConstantAreaLift
import PEPSProofs.BiasConstantRowCount
import PEPSProofs.BiasConstantSupportBounds
import PEPSProofs.BiasConstantTurnCount

/-! Reduction of the torus count in `bias:prop:partialsix` to its
two planar inputs. The cyclic row estimate is unconditional. -/

noncomputable section

namespace PEPSProofs.BiasConstant

theorem sizeEstimate_of_planar (ha : PlanarPolyominoGrowth) (ht : PlanarTurnEstimate) :
    SizeEstimate := by
  exact sizeEstimate_of_counts (areaCount_of_planar_growth ha) (turnCount_of_planar ht) rowCount

/-- The conditional guarantee for `bias:thm:constant`. The remaining
probabilistic bound and both planar estimates are explicit inputs. -/
theorem fixed_bias_of_planar_estimates {D : ℝ} (hD : 0 < D) (hw : WickEstimate D)
    (ha : PlanarPolyominoGrowth) (ht : PlanarTurnEstimate) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (hm : 4 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      letI : Fact (1 < m) := ⟨by omega⟩
      letI : Fact (2 < m) := ⟨by omega⟩
      ∀ (μ : ℂ) (σ ε η : ℝ), 0 < σ → 6 ≤ ‖μ‖ / σ →
        0 < ε → ε < 1 → 0 < η → η < 1 → Guarantee m C μ σ ε η := by
  exact fixed_bias_of_wick_and_size hD hw (sizeEstimate_of_planar ha ht)

end PEPSProofs.BiasConstant
