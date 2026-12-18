import PEPSProofs.CheckerboardSevenFanStep
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.next_eq
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.next_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.send_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.advance_unit
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.send_pending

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_pending),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.attached_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.next_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint, ``PiLp.continuous_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.advance_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.advance_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted, ``PEPSProofs.ReadoutBorn.SevenBoundary.next_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted, ``MeasureTheory.lintegral_prod),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.send_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pending, ``MeasureTheory.lintegral_mono_ae)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for carry old weights and append the independent marked input to the pending law"
