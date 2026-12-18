import PEPSProofs.CheckerboardSevenBondFrontier
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbour
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbours
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_split
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.lift_spin_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sitePrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_spin_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono, ``Finset.card_le_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono, ``Finset.filter_subset_filter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbour, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbour, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbour, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbour, ``Finset.filter_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbours, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbour),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbours, ``Finset.prod_filter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbours, ``Finset.prod_mul_distrib),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.oneRate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_split, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinCharge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_split, ``Real.exp_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.degree_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_spinColumns),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate_split),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteRow_of_spinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.supportSpinSum_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontier_row),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.supportEdgeProduct_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pay_neighbours),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_le_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sevenGauge_spin_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root, ``PEPSProofs.ReadoutBorn.supportSpinSum_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root, ``PEPSProofs.ReadoutBorn.wickEightSpinStates_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le, ``PEPSProofs.ReadoutBorn.RootedPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftRate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.oneRate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le, ``Finset.prod_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lift_spin_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lift_spin_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lift_spin_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frontierSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lift_spin_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lift_spin_bound, ``PEPSProofs.ReadoutBorn.supportSpinSum)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Connected lift. Each inserted vertex restores the gauges on its predecessors."
