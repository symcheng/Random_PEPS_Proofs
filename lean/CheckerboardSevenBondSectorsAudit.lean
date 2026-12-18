import PEPSProofs.CheckerboardSevenBondSectors
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts_flags
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_sectors
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_kernel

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packEight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts_flags, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts_flags, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.flags),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts_flags, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marked),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts_flags, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts_flags, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_nonneg, ``Finset.sum_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_product, ``Equiv.piComm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_product, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_product, ``Fintype.sum_equiv),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_sectors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sector_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_sectors, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.accepts_flags),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_sectors, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_sectors, ``Finset.sum_ite_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_sectors),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_le, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_le, ``norm_prod),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_le, ``norm_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_fields),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.price_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fieldBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_kernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_kernel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_kernel, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for The four marked pairs on an edge, sector sums before absolute values and the sampling bound."
