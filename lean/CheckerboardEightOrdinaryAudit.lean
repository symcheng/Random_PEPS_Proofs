import PEPSProofs.CheckerboardEightOrdinary
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.paid_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_block
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_order
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.core_price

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_empty, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornDefect_ae_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_empty, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_block, ``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_block, ``PEPSProofs.ReadoutBorn.CheckerboardEight.DimerBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardEight.block_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_order, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.core_price, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.inducedEdgeCount_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.core_price, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.tally_sites),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.core_price, ``PEPSProofs.ReadoutBorn.supportBoundaryCount_add_twice_internal),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.core_price, ``Real.exp_le_exp)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 ordinary deletion order and induced-edge charges"
