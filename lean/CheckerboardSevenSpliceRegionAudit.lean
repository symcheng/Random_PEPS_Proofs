import PEPSProofs.CheckerboardSevenSpliceRegion
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rowsIn_site
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.local_labels
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.cut_region
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_moment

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rowsIn_site, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowsIn),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rowsIn_site, ``PEPSProofs.ReadoutBorn.SevenBoundary.sitesIn),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.local_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.edgesIn),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.local_labels, ``PEPSProofs.ReadoutBorn.seedBoundaryEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.local_labels, ``TNLean.PEPS.graphRegionIncidentConfigEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.local_labels, ``PEPSProofs.FrontierFive.Cut.cutAtSite),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cut_region, ``PEPSProofs.ReadoutBorn.SevenBoundary.local_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cut_region, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowsIn_site),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cut_region, ``TNLean.PEPS.graphOpenRegionNetwork_eq_sum_internal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.net),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.port),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.cut_region),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowsIn),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for TNLean open networks and the physical cut kernel"
