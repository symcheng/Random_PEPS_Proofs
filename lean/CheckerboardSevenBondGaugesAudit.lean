import PEPSProofs.CheckerboardSevenBondGauges
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_positive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_spin_pos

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_size, ``PEPSProofs.ReadoutBorn.wickEightSixData),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_positive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeData_positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos, ``List.all_eq_true),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos, ``Array.getElem_mem_toList),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_spin_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_spin_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_spin_pos, ``Rat.cast_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Actual positive black and white gauges in the 148 representative order."
