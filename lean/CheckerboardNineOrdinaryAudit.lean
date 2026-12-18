import PEPSProofs.CheckerboardNineOrdinary
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.block_add
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.block_single
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_block
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_order
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_perimeter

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_block, ``PEPSProofs.ReadoutBorn.CheckerboardNine.block_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_block, ``PEPSProofs.ReadoutBorn.CheckerboardNine.paid_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardNine.block_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardNine.paid_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_perimeter, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.inducedEdgeCount_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_perimeter, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.tally_sites),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_perimeter, ``PEPSProofs.ReadoutBorn.supportBoundaryCount_add_twice_internal)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 ordinary orders and boundary charges"
