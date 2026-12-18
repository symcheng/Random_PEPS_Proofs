import PEPSProofs.CheckerboardSevenOpenLabels
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.labels_open
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.test_product
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.scale_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.kernel_energy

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.labels_open, ``PEPSProofs.ReadoutBorn.SevenBoundary.labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.labels_open, ``PEPSProofs.ReadoutBorn.splitDimerBoundary),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.labels_open, ``PEPSProofs.ReadoutBorn.seedBoundaryEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.test_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.graph_product),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.test_product, ``PEPSProofs.ReadoutBorn.SevenBoundary.labels_open),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scale_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.scale_energy, ``Real.sq_sqrt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.scale_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.denominator)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for open label order and normalization for arbitrary refreshed regions"
