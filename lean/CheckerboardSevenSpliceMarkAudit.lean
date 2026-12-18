import PEPSProofs.CheckerboardSevenSpliceMark
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.mem_others
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sorted_mark
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sorted_other
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.overlay_sorted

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mem_others, ``PEPSProofs.ReadoutBorn.SevenBoundary.others),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mem_others, ``PEPSProofs.ReadoutBorn.SevenBoundary.Cross),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sorted_mark, ``PEPSProofs.ReadoutBorn.SevenBoundary.sortBonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sorted_other, ``PEPSProofs.ReadoutBorn.SevenBoundary.sortBonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sorted_other, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_others),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.overlay_sorted, ``PEPSProofs.ReadoutBorn.SevenBoundary.overlay),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.overlay_sorted, ``PEPSProofs.ReadoutBorn.SevenBoundary.sorted_other),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.overlay_sorted, ``PEPSProofs.ReadoutBorn.SevenBoundary.sorted_mark),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.overlay_sorted, ``PEPSProofs.ReadoutBorn.SevenBoundary.mark),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.overlay_sorted, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_others)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for one marked edge among the actual joining bonds"
