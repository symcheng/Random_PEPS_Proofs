import PEPSProofs.CheckerboardNineShapeTail
import PEPSProofs.CheckerboardNineTorusWindow

/-! Discharge the window input and sum the D = 9 deterministic support charges. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)

theorem window_decay : WindowDecay := by
  intro L _ _ _ S hS hn
  let v : S := Classical.choice hS.nonempty
  let A : RootedTorusSupport v.val S.card := ⟨S, v.property, rfl, hS⟩
  exact torus_decay S hS hn (torusSupport_boundary_le_twice_card_add_two A)

theorem shape_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
      (v : TorusVertex L L) (R : ℕ),
      (∑ S ∈ exteriorRootComponents (torusGraph L L) (torusPrefixBall v R) v, shapeCharge S) ≤
        C * (995 / 1000) ^ R := by
  exact tail_of_decay window_decay

end PEPSProofs.ReadoutBorn.CheckerboardNine
