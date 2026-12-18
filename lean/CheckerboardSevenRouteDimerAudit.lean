import PEPSProofs.CheckerboardSevenRouteDimer
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_labels
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_drop
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_send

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.no_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.align_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimerLaunch),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_reverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Dimer transfer with arbitrary independent pending inputs under the mixed prices"
