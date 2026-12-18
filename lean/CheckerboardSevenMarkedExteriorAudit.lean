import PEPSProofs.CheckerboardSevenMarkedExterior
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_of_selected
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_total
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_disjoint
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_resummed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.det_resummed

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_of_selected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Isolated),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_of_selected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_internal),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_of_selected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked_inside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_of_selected, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_of_selected, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Isolated),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_stable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cluster_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support, ``ManyBody.Edge.ofAdj_endpoints),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_of_selected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.isolated_support),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_masks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.paired),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_product, ``Finset.prod_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_product, ``Finset.prod_sdiff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_disjoint, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_resummed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mask_total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_resummed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.resummed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_resummed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_resummed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_disjoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_resummed, ``Finset.prod_ite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_resummed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_resummed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_resummed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_survivors),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_resummed, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 7 summation over the complement of the selected faces"
