import PEPSProofs.CheckerboardNineActive
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.weaken
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.active_min
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.input_of_active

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.weaken, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_min, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.weaken),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_min, ``PEPSProofs.ReadoutBorn.CheckerboardNine.reduce_to_nine),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_min, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ActiveCut),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.active_min),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mark_inter),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.active_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_end),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.pay_inactive),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_swap),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.input_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_of_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.input_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.DimerInput)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 reduction to the two active site fourth moment"
