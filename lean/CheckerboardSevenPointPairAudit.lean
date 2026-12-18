import PEPSProofs.CheckerboardSevenPointPair
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_pair
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.drop_pair
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.send_pair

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_mixed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_traced),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairRate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_drop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.restPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.restPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.send_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposit)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for paired inverse moments with a shared continuation and a fresh unit direction"
