import PEPSProofs.CheckerboardDirectPolygon
import PEPSProofs.CheckerboardDirectStep
import PEPSProofs.CheckerboardJointSampling

/-! Binary fixed and adaptive projective sampling on independent sets for D ≥ 10. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped ENNReal ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardDirect

open TNLean.PEPS (TorusVertex torusGraph)
variable {D : ℕ}

theorem joint_independent (hD : 10 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (color : Set (TorusVertex L L)),
        (∀ u ∈ color, ∀ w ∈ color, ¬(torusGraph L L).Adj u w) →
        CheckerboardJointGuarantee L D 2 color C β := by
  obtain ⟨C, β, hC, hβ, h⟩ := uniform_step (by omega : D ≠ 0) (exterior_tail hD)
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ color hc
  exact checkerboard_joint_of_step (by omega) hC hβ (h L color hc)

/-- Both protocol quantifiers in ext:thm:checkerboardsixqubits, for p = 2 and D ≥ 10. -/
theorem joint (hD : 10 ≤ D) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)] (hEven : 2 ∣ L) (phase : ZMod 2),
        CheckerboardJointGuarantee L D 2
          {v | checkerboardSevenBlack hEven phase v = true} C β := by
  obtain ⟨C, β, hC, hβ, h⟩ := joint_independent hD
  refine ⟨C, β, hC, hβ, ?_⟩
  intro L _ _ _ hEven phase
  apply h
  intro u hu w hw he
  exact checkerboardSevenBlack_adj hEven phase he
    ((show checkerboardSevenBlack hEven phase u = true from hu).trans
      (show checkerboardSevenBlack hEven phase w = true from hw).symm)

end PEPSProofs.ReadoutBorn.CheckerboardDirect
