import PEPSProofs.CheckerboardSevenFanWide
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.wide_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.wide_block
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.wide_trace
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pair
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.wide_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_wide_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.whiteOrder),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_entry, ``PEPSProofs.ReadoutBorn.coordinate_reindexSample),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_entry, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.wideMap),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_entry, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_block, ``PEPSProofs.ReadoutBorn.SevenBoundary.wide),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_block, ``Real.sq_sqrt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.wide_block),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.wide_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_trace, ``Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.paired),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pair, ``Complex.continuous_normSq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.wide_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.wide_cost, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_wide_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.wide_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_wide_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_wide_cost, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for full dimer preparation with arbitrary physical row count and purified black partner"
