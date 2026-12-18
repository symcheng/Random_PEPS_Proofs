import PEPSProofs.CheckerboardNineGauge
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.length_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.boundary
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.reverse_power
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.row_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.base_row
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.spin_row
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.two_predecessors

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.length_bound, ``PEPSProofs.ReadoutBorn.wickSpinDistance_le_three),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.boundary, ``PEPSProofs.ReadoutBorn.CheckerboardNine.length_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.boundary, ``PEPSProofs.ReadoutBorn.wickSpinLength_pos_of_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.row_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.reverse_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.row_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.length_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.row_eq, ``PEPSProofs.ReadoutBorn.wickSpinDistance_le_three),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.base_row, ``PEPSProofs.ReadoutBorn.CheckerboardNine.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.base_row, ``PEPSProofs.ReadoutBorn.CheckerboardNine.row_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.spin_row, ``PEPSProofs.ReadoutBorn.CheckerboardNine.base_row),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.two_predecessors, ``PEPSProofs.ReadoutBorn.CheckerboardNine.spin_row)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 real row bounds for arbitrary predecessor spins"
