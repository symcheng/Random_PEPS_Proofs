import PEPSProofs.CheckerboardNineFaces
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.face_offsets
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.face_symmetries
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.face_invariant
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.face_stats_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.face_entry
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.square_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.oriented_square
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_oriented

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.face_invariant, ``PEPSProofs.ReadoutBorn.CheckerboardNine.face_symmetries),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.face_entry, ``PEPSProofs.ReadoutBorn.CheckerboardNine.face_offsets),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.oriented_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.face_stats_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.oriented_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.square_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.oriented_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.face_invariant),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.oriented_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.face_entry),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_oriented, ``PEPSProofs.ReadoutBorn.CheckerboardNine.oriented_square)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 orientation invariance and torus translation of both face statistics"
