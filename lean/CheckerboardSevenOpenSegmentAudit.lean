import PEPSProofs.CheckerboardSevenOpenSegment
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.earlier_closed
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.piece_charge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.mixed_charge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.traced_charge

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.earlier_closed, ``PEPSProofs.ReadoutBorn.SevenBoundary.earlier),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.earlier_closed, ``PEPSProofs.FrontierFive.Cut.exposedEndpoint_eq_of_incident),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.piece_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.piece_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.earlier_closed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.piece_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.piece_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_charge, ``PEPSProofs.ReadoutBorn.history),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_charge, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.traced_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.piece_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.traced_charge, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for mixed and fully traced conditional estimates for one common D=7 segment"
