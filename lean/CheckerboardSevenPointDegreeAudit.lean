import PEPSProofs.CheckerboardSevenPointDegree
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_bond_iff
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_degree
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_bond_iff, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_bond_iff, ``TNLean.PEPS.IncidentEdge.other),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree, ``PEPSProofs.ReadoutBorn.SevenBoundary.bondSites),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree, ``PEPSProofs.ReadoutBorn.SevenBoundary.neighborSites),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree, ``Fintype.card_congr),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_degree)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the support degree in the active singleton moment"
