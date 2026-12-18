import PEPSProofs.CheckerboardSevenPointPay
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_active
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_idle
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_traced
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_joint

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_active, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_active, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_separate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_active, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_idle, ``PEPSProofs.ReadoutBorn.SevenBoundary.idle_average),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_idle, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_separate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_idle, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_idle, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_idle),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed, ``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_le),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_traced, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_traced, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_idle),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_traced, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_traced, ``PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_traced, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_le),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_traced),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_joint, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_price)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the mixed, traced and paired prices of every eligible graph singleton"
