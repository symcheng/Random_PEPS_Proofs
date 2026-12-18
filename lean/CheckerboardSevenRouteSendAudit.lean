import PEPSProofs.CheckerboardSevenRouteSend
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.crossed_recipient
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.accounts_send
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.budget_away
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.budget_light
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.crossed_recipient, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.crossed_recipient, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.crossed_recipient, ``PEPSProofs.ReadoutBorn.SevenBoundary.hits),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_exterior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.incomingCount),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_send, ``Fintype.sum_sum_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_away, ``PEPSProofs.ReadoutBorn.SevenBoundary.Budget),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_exists),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.singleton_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_drop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_drop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_exists),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.singleton_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.crossed_recipient),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_away),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_exists),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_restrict),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.singleton_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.crossed_recipient),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_send),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_dimer_drop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_away),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_drop)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Each type of block preserves the pending counts and joint budget"
