import PEPSProofs.CheckerboardSevenMarkedSplit
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_twice
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_outside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_inside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_support
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_compatible
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.no_touch
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.auxiliary_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_free_of_outer
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.idle_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.site_split
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_split
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.det_factor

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_twice, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_outside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_outside, ``PEPSProofs.ReadoutBorn.replicaAtSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.CutFree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_inside, ``PEPSProofs.incidentToTouch),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_support, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.internal_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_support, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_support, ``ManyBody.Edge.ofAdj_endpoints),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outerWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictTo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outerWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outerFactor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.no_touch, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_disjoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.auxiliary_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_of_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.auxiliary_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.auxiliary_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.no_touch),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_free_of_outer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.no_touch),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_free_of_outer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.idle_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.unitCoeff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.site_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.site_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_inside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.site_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.idle_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.site_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_disjoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.site_split),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_free_of_outer),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.splice_support),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_split, ``Finset.prod_mul_distrib),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rearrange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outer_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.auxiliary_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.weight_split),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_resummed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_split),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_factor, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 7 two exterior contractions in the marked determinant"
