import PEPSProofs.CheckerboardNinePacking
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.positive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.packed_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.pack
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.packed_activity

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_pos, ``PEPSProofs.ReadoutBorn.CheckerboardNine.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pack, ``PEPSProofs.ReadoutBorn.CheckerboardNine.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pack, ``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_activity, ``PEPSProofs.ReadoutBorn.CheckerboardNine.positive),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_activity, ``PEPSProofs.ReadoutBorn.CheckerboardNine.pack),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_activity, ``PEPSProofs.ReadoutBorn.CheckerboardNine.activity),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_activity, ``PEPSProofs.ReadoutBorn.checkerboard_leafCount)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 square-root activity after independent-set packing"
