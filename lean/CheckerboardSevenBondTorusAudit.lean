import PEPSProofs.CheckerboardSevenBondTorus
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite_adj
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.torus_opening
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_opening

open Lean Elab Command

-- Check the transitive axioms of public project theorems, including imported proof terms.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants do
    if (`PEPSProofs).isPrefixOf name then
      if let .thmInfo _ := info then
        let axioms ← Lean.collectAxioms name
        let extra := axioms.filter (fun axiomName ↦ !standard.contains axiomName)
        unless extra.isEmpty do
          throwError m!"{name} uses nonstandard axioms: {extra}"
        count := count + 1
  unless count > 0 do
    throwError "No PEPSProofs theorems found"
  logInfo m!"Checked axioms for {count} PEPSProofs theorem declarations"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite_adj, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite_adj, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree, ``Finset.card_le_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torus_opening, ``PEPSProofs.ReadoutBorn.torus_rootedDeletionPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torus_opening, ``PEPSProofs.ReadoutBorn.twice_wickLostInteriorEdges_add_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torus_opening, ``TNLean.PEPS.card_incidentEdge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.torus_opening, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lifted_field_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.openedPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened, ``TNLean.PEPS.card_incidentEdge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_opening, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_opened),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_opening, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torus_opening),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_opening, ``PEPSProofs.ReadoutBorn.RootedPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_torus_opening, ``PEPSProofs.ReadoutBorn.wickLostInteriorEdges)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Open the actual torus. The same rooted lift bounds seam size and the marked fourth moment."
