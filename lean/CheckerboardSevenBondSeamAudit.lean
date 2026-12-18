import PEPSProofs.CheckerboardSevenBondSeam
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_mul
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_cancel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.field_lift
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_lift
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.lifted_field_sum_le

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge, ``le_max_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_le, ``Finset.le_sup'),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_mul, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_mul, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_mul, ``mul_div_cancel₀),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.prod_wickInteriorEdges),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.prod_edge_sites_of_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges, ``PEPSProofs.ReadoutBorn.wickLostInteriorEdges),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_cancel, ``PEPSProofs.ReadoutBorn.supportEdgeProduct_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamWeight_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_lift, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_edges),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_lift, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_cancel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_lift, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.price_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_lift, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.liftSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_lift, ``Finset.prod_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_lift, ``PEPSProofs.ReadoutBorn.wickEightSupportFields),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_lift, ``PEPSProofs.ReadoutBorn.spinAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_lift, ``PEPSProofs.ReadoutBorn.supportSpinSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_lift, ``Finset.sum_nbij'),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lifted_field_sum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_lift),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lifted_field_sum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.field_sum_lift),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lifted_field_sum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lift_spin_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lifted_field_sum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seamMax_ge)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Bound the opened interior bonds using four incident legs per vertex and the finite kernel maximum."
