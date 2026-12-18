import PEPSProofs.CheckerboardSevenRouteSplit
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_exists
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_clear
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_count
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.count_away
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.accounts_drop
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.singleton_count
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_restrict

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_exists, ``PEPSProofs.ReadoutBorn.SevenBoundary.outer_sides),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_exists, ``Equiv.sumCompl),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.Accounts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.Aligned.left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.Aligned.right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_count, ``PEPSProofs.ReadoutBorn.SevenBoundary.incomingCount),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_count, ``Fintype.sum_sum_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_away, ``Finset.sum_eq_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_away, ``PEPSProofs.ReadoutBorn.SevenBoundary.incomingCount),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_clear),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts, ``PEPSProofs.ReadoutBorn.SevenBoundary.count_away),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.accounts_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.singleton_count, ``PEPSProofs.ReadoutBorn.SevenBoundary.incomingCount),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.singleton_count, ``TNLean.PEPS.isRegionBoundaryEdge_touches),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_restrict, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_accounts),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_restrict, ``PEPSProofs.ReadoutBorn.SevenBoundary.outer_sides),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_restrict, ``TNLean.PEPS.isRegionBoundaryEdge_touches)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Split the pending counts at the actual recipients and isolate dimer inputs"
