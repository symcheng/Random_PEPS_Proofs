import PEPSProofs.CheckerboardEightGauge
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.row_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.base_row
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.spin_row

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardNine.length_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.length_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_eq, ``PEPSProofs.ReadoutBorn.wickSpinLength_pos_of_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.row_eq, ``PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.row_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.reverse_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.row_eq, ``PEPSProofs.ReadoutBorn.wickSpinDistance_le_three),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.base_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.Checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.base_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.mem_profiles),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.base_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.row_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.base_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.spin_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.base_row),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.spin_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.spin_row, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rank_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 integer to real rows, including boundary factors"
