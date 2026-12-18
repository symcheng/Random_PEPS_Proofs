import PEPSProofs.CheckerboardNineCharge
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.packed_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.polygon_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.shape_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.mass_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.charge_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.charge_of_decay
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.order_le_charge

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_loss),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.packed),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.polygon_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mass),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.shape_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.polygon_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.shape_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.shape_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.window_identity),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.charge_pos, ``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.charge_of_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mass_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.charge_of_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.charge_of_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.shape_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.order_le_charge, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_of_core),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.order_le_charge, ``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 shape charge, polygon conversion and torus seam"
