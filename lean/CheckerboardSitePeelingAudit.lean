import PEPSProofs.CheckerboardGaugeRows

import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_by_site
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le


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
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_by_site, ``PEPSProofs.ReadoutBorn.supportSpinSum_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_by_site, ``PEPSProofs.ReadoutBorn.rootedPeeling_root_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_by_site),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for site-dependent peeling and its uniform special cases"
