import PEPSProofs.CheckerboardNineTorusWindow
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.free_score
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.torus_score
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.size_base
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.torus_decay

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_score, ``PEPSProofs.ReadoutBorn.CheckerboardNine.window_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_score, ``PEPSProofs.ReadoutBorn.CheckerboardNine.free_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_score, ``PEPSProofs.ReadoutBorn.readoutEight_torusWord_eq_free_of_not_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_score, ``PEPSProofs.ReadoutBorn.readoutEight_torusWord_valid),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_score, ``PEPSProofs.ReadoutBorn.card_readoutEightActiveWindows_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.size_base)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the D = 9 torus window sum and polygon-rate conversion"
