import PEPSProofs.CheckerboardEightRows
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.tests
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.mem_profiles
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.shift_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_bounds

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tests, ``PEPSProofs.ReadoutBorn.CheckerboardEight.profiles),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tests, ``PEPSProofs.ReadoutBorn.wickSpinStates_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mem_profiles, ``PEPSProofs.ReadoutBorn.CheckerboardEight.profiles),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.shift_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardEight.shift),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.shift_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardEight.spin),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardEight.numerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_bounds, ``PEPSProofs.ReadoutBorn.wickSpinDistance_le_three)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 color gauges and the 294 row indices"
