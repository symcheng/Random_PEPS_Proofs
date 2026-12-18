import PEPSProofs.CheckerboardSevenOpenProduct
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_edge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.split_edge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.graph_product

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.by_site),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.coefficient_support),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_expand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge, ``PEPSProofs.gaussianGraphSplit_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge, ``QICLean.HaarProjection.law_map_sampleEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.at_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_edge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.by_output),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_support),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_edge, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_le_columns),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.graph_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_edge)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for graph inverse moments for arbitrary open-edge purifications"
