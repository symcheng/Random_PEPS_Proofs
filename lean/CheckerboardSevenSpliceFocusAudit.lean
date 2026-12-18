import PEPSProofs.CheckerboardSevenSpliceFocus
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sum_active
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.focus_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.focus_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_focus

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_active, ``Fintype.sum_sum_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_active, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.focus),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.carry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry, ``Matrix.one_mulVec),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.focus_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.carry_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_focus, ``PEPSProofs.ReadoutBorn.SevenBoundary.focus),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_focus, ``PiLp.continuous_toLp)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for selecting the active row pair without changing the norm or energy"
