import PEPSProofs.CheckerboardStarPlanarWitnessTable
import PEPSProofs.CheckerboardStarPlanarWitnessSound

/-! The witness checker's price ledger composes through every referenced
row. Each recursive call shortens the remaining deletion horizon. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar.PlanarWitnessTable

/-- Interpret a checked witness using the one-deletion estimate and the
three terminal bounds. The interpretation may depend on the remaining
distance. References preserve that interpretation under trimming and
color-preserving motion. -/
theorem interpret (table : PlanarWitnessTable) (black : StarPoint → Bool)
    (hBlocks : ∀ block < table.blocks.size, table.checkBlock black block = true)
    (bound : ℕ → PlanarCutSummary → ℕ → Prop)
    (hTerminal : ∀ (distance : ℕ) (node : PlanarWitnessNode)
      (J : Finset StarPoint) (_ : J ⊆ node.header.cut.fresh node.root)
      (keep : Bool) (certificate : PlanarWitnessBound) (upper : ℕ),
      (∀ index motion, certificate ≠ .reference index motion) →
      node.checkChild black table.lookup J keep certificate = some upper →
      bound distance (node.child J keep) upper)
    (hReference : ∀ (distance : ℕ) (child : PlanarCutSummary)
      (motion : StarPlaneMotion) (upper : ℕ), motion.PreservesColor →
      bound distance (child.trim.map motion) upper → bound distance child upper)
    (hStep : ∀ (distance : ℕ) (node : PlanarWitnessNode)
      (matrix scalar : Finset StarPoint → ℕ),
      node.header.cut.ValidDeletion black node.root node.deletion →
      (∀ J ⊆ node.header.cut.fresh node.root, bound distance (node.child J true) (matrix J)) →
      (node.deletion = .mixed →
        ∀ J ⊆ node.header.cut.fresh node.root, bound distance (node.child J false) (scalar J)) →
      (node.header.cut.deletionRow black node.root node.deletion matrix scalar).chargeAt 99999 100000 ≤
        node.header.upper →
      bound (distance + 1) node.header.cut node.header.upper)
    {index distance : ℕ} {node : PlanarWitnessNode}
    (hNode : table.node? index = some node) (hDistance : node.header.depth ≤ distance) :
    bound distance node.header.cut node.header.upper := by
  induction distance using Nat.strong_induction_on generalizing index node with
  | h distance ih =>
    have hCheck := table.checked_of_node black hBlocks hNode
    obtain ⟨hDepth, hDelete, matrix, scalar, hInputs, hCharge⟩ :=
      node.check_sound black table.lookup hCheck
    have hPredecessor : distance - 1 + 1 = distance := by omega
    have child_bound (J : Finset StarPoint) (hJ : J ⊆ node.header.cut.fresh node.root)
        (keep : Bool) (certificate : PlanarWitnessBound) (upper : ℕ)
        (hChild : node.checkChild black table.lookup J keep certificate = some upper) :
        bound (distance - 1) (node.child J keep) upper := by
      cases certificate with
      | generalStop trim =>
        exact hTerminal _ node J hJ keep (.generalStop trim) upper (by intro; simp) hChild
      | blackStarStop trim =>
        exact hTerminal _ node J hJ keep (.blackStarStop trim) upper (by intro; simp) hChild
      | starRestart =>
        exact hTerminal _ node J hJ keep .starRestart upper (by intro; simp) hChild
      | reference index motion =>
        obtain ⟨other, hOther, hValid, hUpper, _⟩ :=
          table.checked_of_reference black hBlocks node J keep motion hChild
        have hShorter := hValid.2.2.1
        have hBound := ih (distance - 1) (by omega) hOther (by omega)
        rw [hValid.2.1, hUpper] at hBound
        exact hReference _ _ motion upper hValid.1 hBound
    have hMatrix (J : Finset StarPoint) (hJ : J ⊆ node.header.cut.fresh node.root) :
        bound (distance - 1) (node.child J true) (matrix J) := by
      obtain ⟨input, _, _, hPrice, _⟩ := hInputs J hJ
      exact child_bound J hJ true input.matrix (matrix J) hPrice
    have hScalar (hMixed : node.deletion = .mixed)
        (J : Finset StarPoint) (hJ : J ⊆ node.header.cut.fresh node.root) :
        bound (distance - 1) (node.child J false) (scalar J) := by
      obtain ⟨input, _, _, _, hPrice⟩ := hInputs J hJ
      rw [ite_eq_left hMixed] at hPrice
      exact child_bound J hJ false input.scalar (scalar J) hPrice
    rw [← hPredecessor]
    exact hStep _ node matrix scalar hDelete hMatrix hScalar hCharge

end PEPSProofs.ReadoutBorn.CheckerboardStar.PlanarWitnessTable
