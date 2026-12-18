import PEPSProofs.CheckerboardEightDimerTorus
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.mark_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.torus_dimer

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mark_pair, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mark_pair, ``PEPSProofs.ReadoutBorn.CheckerboardEight.permitted),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardEight.dimer_of_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardEight.mark_pair)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 actual torus dimer with a partial history on one color"
