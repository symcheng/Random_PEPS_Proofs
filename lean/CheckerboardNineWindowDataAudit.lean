import PEPSProofs.CheckerboardNineWindowData
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.log_interval
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.exactLog_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.score_le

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.log_interval, ``PEPSProofs.ReadoutBorn.readoutEight_logBounds_enclosed),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exactLog_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.log_interval),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.score_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.exactLog_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.windowTest, ``PEPSProofs.ReadoutBorn.readoutEightWindowValid),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.windowTest, ``PEPSProofs.ReadoutBorn.CheckerboardNine.upper),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.upper, ``PEPSProofs.ReadoutBorn.CheckerboardNine.correction),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.upper, ``PEPSProofs.ReadoutBorn.CheckerboardNine.terms),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.terms, ``PEPSProofs.ReadoutBorn.readoutEightWindowSymmetry),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.translate, ``PEPSProofs.ReadoutBorn.CheckerboardNine.potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.translate, ``PEPSProofs.ReadoutBorn.readoutEightWindowLeftStrip),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.translate, ``PEPSProofs.ReadoutBorn.readoutEightWindowRightStrip)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 strip potential and signed logarithm intervals"
