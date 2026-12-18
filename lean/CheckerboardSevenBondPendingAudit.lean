import PEPSProofs.CheckerboardSevenBondPending
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_shrink
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_send
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.total_degree_add
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_add
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_send
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_potential
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_potential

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add, ``Finset.filter_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_shrink, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_shrink, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Pending),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_send, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_send, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sendTo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.total_degree_add, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.total_degree_add, ``Finset.sum_boole),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_add, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.total_degree_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_add, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_add, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_send, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_send, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sendTo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_potential, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_potential, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Pending),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_potential, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_subset_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_potential, ``PEPSProofs.ReadoutBorn.closedSupportNeighborhood_card_le_five_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_potential, ``PEPSProofs.torus_degree_four)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for capacity, edge charges and seed errors for reversed blocks"
