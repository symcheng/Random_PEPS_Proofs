import PEPSProofs.CheckerboardSevenMarkedTorus
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.support_connected
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.support_stable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.support_exterior
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.support_seed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_survivors
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.support_masks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_connected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_connected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_connected, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_connected, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_subset_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_connected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_stable, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_stable, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_connected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_exterior, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_exterior, ``PEPSProofs.ReadoutBorn.mem_replicaRootComponent),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_exterior, ``SimpleGraph.induceHomOfLE),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_seed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_seed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_connected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_seed, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlockGrowth_at_vertex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_seed, ``Finset.one_lt_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_survivors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_exterior),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_survivors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.interior_cancel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_survivors, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_survivors, ``Finset.sum_fiberwise_of_maps_to),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_survivors, ``Finset.sum_filter_add_sum_filter_not),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_masks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_masks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_masks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_masks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_masks, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_mono)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 7 face halo, surviving supports and exterior masks"
