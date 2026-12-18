import PEPSProofs.CheckerboardSevenBondCertificate
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.driftPrices_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.driftIndex_lt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenPotential_free
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_window_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftPrices_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftPrices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftIndex_lt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftPrices_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftIndex_lt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenPotential_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenPotential),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_codes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenPotential_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SevenWindowChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_strip_checks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_window_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_of_counts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.polygonSeries_le_of_orderSixteen_prefix),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonCounts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SevenWindowChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for The fixed D=7 laws and potentials leave three finite checks and the routed Gaussian bounds."
