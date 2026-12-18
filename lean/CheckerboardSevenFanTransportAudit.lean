import PEPSProofs.CheckerboardSevenFanTransport
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.readBond_rows
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.delivered_relabel
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.exchange_overlay
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.frontier_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.frontier_relabel
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.frontier_same
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.frontier_split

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_rows, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_rows, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_relabel, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_relabel, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_delivery),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.exchange_overlay, ``PEPSProofs.ReadoutBorn.SevenBoundary.exchange),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.exchange_overlay, ``PEPSProofs.ReadoutBorn.SevenBoundary.overlay),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.exchange_overlay, ``Equiv.swap_apply_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_relabel, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_amplitude),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_relabel, ``PEPSProofs.ReadoutBorn.SevenBoundary.exchange_overlay),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_same, ``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_relabel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_same, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_law),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_same, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_same, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_relabel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.frontier_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.overlay)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for transport of the residual graph with old inputs and one marked direction"
