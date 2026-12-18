import PEPSProofs.CheckerboardSevenBondAttachment
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.attach_block
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.attach_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.attach_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_cut_append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment.mono_cost)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the two-cut composition and its no-gift singleton specialization."
