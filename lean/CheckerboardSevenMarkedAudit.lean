import PEPSProofs.CheckerboardSevenMarked
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_subset
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_internal
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.internal_congr
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_congr
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_inter
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_masks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_subset, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_mono, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_mono, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_internal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_internal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_internal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_internal),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.internal_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.internal_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.internal_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.internal_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected, ``PEPSProofs.ReadoutBorn.mem_closedSupportNeighborhood_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected, ``PEPSProofs.AmplitudeFinitePowers.componentPatch_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected, ``PEPSProofs.AmplitudeFinitePowers.componentPatch_connected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected, ``PEPSProofs.AmplitudeFinitePowers.componentPatch_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected, ``PEPSProofs.AmplitudeFinitePowers.mem_componentPatch),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_inter, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_inter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_masks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_masks, ``Finset.sum_bij')]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 7 marked supports, connectivity, and free exterior masks"
