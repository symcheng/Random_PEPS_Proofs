import PEPSProofs.CheckerboardSevenOpenGraph
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.at_endpoint
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.inactive_support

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable, ``PEPSProofs.measurable_gaussianGraphRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.at_endpoint, ``PEPSProofs.FrontierFive.Cut.localIndexEquiv_cutAtSite),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.at_endpoint, ``PEPSProofs.FrontierFive.Cut.exposedEndpoint_incident),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_support, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_support, ``PEPSProofs.ReadoutBorn.SevenBoundary.outputTag),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_support, ``PEPSProofs.partialAmplitude),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_support, ``Finset.prod_eq_zero)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for graph cut labels, measurability and identity support"
