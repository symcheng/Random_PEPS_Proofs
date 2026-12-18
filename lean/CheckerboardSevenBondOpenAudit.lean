import PEPSProofs.CheckerboardSevenBondOpen
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_free
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exists_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.chain_transfer
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_strip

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.maskedEnd),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exists_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exists_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.mono, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.floor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.mono, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.start),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.chain_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.end_transfer),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.chain_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.chain_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.chain_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.chain_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_strip, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.chain_transfer),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_strip, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_chain),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_strip, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.initialMass_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_strip, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.start)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for The initial mass and alternating transfer produce a common path for a weighted family of strips."
